# The Futurama Theorem: Complete Proof Structure

> **Note**: This document is reference material for the pen-and-paper proof. The actual Lean implementation in `PBenda/KeelerAlgorithm.lean` differs in some details:
> - Uses `Sym2 α` for transpositions instead of ordered pairs
> - Mathlib uses right-to-left composition: `(σ * τ)(a) = σ(τ(a))`, opposite to the left-to-right convention used below
>
> See `PROOF_PLAN.md` for the formalized proof structure.

This document provides a meticulous description of Ken Keeler's proof of the Futurama Theorem, based on the original chalkboard proof from "The Prisoner of Benda" and subsequent mathematical analyses.

## Theorem Statement

**Keeler's Theorem (The Futurama Theorem):**
Let A be a finite set with |A| > 1, and let x, y ∉ A. Any permutation π of A can be reduced to the identity permutation by composing it with a sequence of transpositions, where each transposition involves exactly one of x or y (but not both together until the final optional step).

**Interpretation:** No matter how minds have been scrambled among a group of people, everyone can be restored to their original body using at most two additional "clean" people who haven't swapped before.

---

## Notation

| Symbol | Meaning |
|--------|---------|
| `[n]` | The set {1, 2, ..., n} |
| `(a b)` | Transposition: swaps a and b |
| `(a₁ a₂ ... aₖ)` | k-cycle: sends a₁→a₂→a₃→...→aₖ→a₁ |
| `π` | A permutation (the "scrambled" state) |
| `x, y` | The two helper elements (fresh bodies) |
| `στ` | Composition: apply σ first, then τ |

**Convention:** We use left-to-right composition: in `στ`, we apply σ first.

---

## The Chalkboard Proof (Keeler's Original)

### Step 1: Reduce to k-cycles

Any permutation decomposes into disjoint cycles. Since disjoint cycles commute and act on separate elements, we can handle each cycle independently. Thus, it suffices to prove the theorem for a single k-cycle.

### Step 2: Set up the k-cycle

Let π be a k-cycle on [n] = {1, 2, ..., n}. Without loss of generality, write:

```
π = (1  2  3  ...  k  k+1  ...  n)
    (2  3  4  ...  1  k+1  ...  n)
```

This means:
- π(1) = 2
- π(2) = 3
- ...
- π(k-1) = k
- π(k) = 1
- π(i) = i for i > k (fixed points)

In cycle notation: **π = (1 2 3 ... k)**

### Step 3: Introduce helper bodies

Introduce two "new bodies" {x, y} and extend π to π* on [n] ∪ {x, y}:

```
π* = (1  2  ...  k  k+1  ...  n  x  y)
     (2  3  ...  1  k+1  ...  n  x  y)
```

So x and y are initially fixed by π*.

### Step 4: Construct the correction sequence σ

For any i with 1 ≤ i < k, let σ be the (left-to-right) series of switches:

```
σ = (x,1)(x,2)...(x,i)(y,i+1)(y,i+2)...(y,k)(x,i+1)(y,1)
```

**Broken down:**
1. **(x,1)(x,2)...(x,i)**: Swap x with elements 1 through i in sequence
2. **(y,i+1)(y,i+2)...(y,k)**: Swap y with elements i+1 through k in sequence
3. **(x,i+1)**: Swap x with element i+1
4. **(y,1)**: Swap y with element 1

**Key properties of σ:**
- Each transposition involves exactly one of {x, y}
- All transpositions are distinct from those in π
- No transposition (x,y) is used (yet)

### Step 5: Verify π*σ inverts the cycle

By "routine verification" (Keeler's words), composing π* with σ yields:

```
π*σ = (1  2  ...  n  x  y)
      (1  2  ...  n  y  x)
```

This means:
- **All elements of [n] return to themselves** (the k-cycle is undone)
- **x and y are swapped** (but this can be fixed with one final (x,y) if needed)

---

## Why This Works: Detailed Trace

Let's trace through a concrete example with k = 4 (a 4-cycle) and i = 2.

**Initial state:** π = (1 2 3 4) means 1→2→3→4→1

**The sequence:** σ = (x,1)(x,2)(y,3)(y,4)(x,3)(y,1)

**Tracking minds through each step:**

| Step | Transposition | Body 1 | Body 2 | Body 3 | Body 4 | Body x | Body y |
|------|--------------|--------|--------|--------|--------|--------|--------|
| Start (after π) | - | 2's mind | 3's mind | 4's mind | 1's mind | x's mind | y's mind |
| 1 | (x,1) | x's mind | 3's mind | 4's mind | 1's mind | 2's mind | y's mind |
| 2 | (x,2) | x's mind | 2's mind | 4's mind | 1's mind | 3's mind | y's mind |
| 3 | (y,3) | x's mind | 2's mind | y's mind | 1's mind | 3's mind | 4's mind |
| 4 | (y,4) | x's mind | 2's mind | y's mind | 4's mind | 3's mind | 1's mind |
| 5 | (x,3) | x's mind | 2's mind | 3's mind | 4's mind | y's mind | 1's mind |
| 6 | (y,1) | 1's mind | 2's mind | 3's mind | 4's mind | y's mind | x's mind |

**Result:** Bodies 1-4 have their original minds. Bodies x and y are swapped.

---

## Three Key Lemmas (from Cut-the-Knot)

These lemmas formalize the algebraic manipulations:

### Lemma 1: Removing an element from a cycle
```
(a b c ... e f)(a b) = (a)(b c ... e f)
```
A transposition of the first two cycle elements "peels off" the first element.

### Lemma 2: Inserting an external element
```
(a b c ... e f)(a x) = (x a b c ... e f)    [where x is external]
```
Swapping a cycle element with an external element inserts that external element.

### Lemma 3: Decomposing a 4-cycle with helpers
```
(a x y b)(x b) = (a x)(b y)
```
A 4-cycle containing both helpers can be split into two disjoint 2-cycles.

---

## General Algorithm

### Input
- A permutation π on a finite set A
- Two fresh elements x, y ∉ A

### Algorithm

```
1. Decompose π into disjoint cycles: π = c₁ c₂ ... cₘ

2. For each non-trivial cycle cⱼ = (a₁ a₂ ... aₖ) with k ≥ 2:

   a. Apply the sequence:
      (x, a₁)(x, a₂)...(x, aᵢ)(y, aᵢ₊₁)...(y, aₖ)(x, aᵢ₊₁)(y, a₁)

      where i = ⌊k/2⌋ (or any 1 ≤ i < k)

   b. This restores all aⱼ to their original positions
   c. x and y end up swapped (but this is fine for now)

3. After processing all cycles:
   - If x and y are swapped, apply (x, y) if allowed
   - If (x, y) is not allowed, x and y remain swapped but all of A is restored
```

### Complexity

**Keeler's Original Algorithm** (implemented in this project):
- For a k-cycle: exactly **k + 2** transpositions (leaves helpers swapped)
- For a permutation with m disjoint cycles of sizes k₁, k₂, ..., kₘ: **n + 2m + (m mod 2)** transpositions (where n = Σkⱼ), including a final (x,y) swap if m is odd
- Optimal for m ≤ 2 cycles only

**Evans-Huang-Nguyen Optimal Bound** (2014):
- For any permutation with m cycles and n moved elements: **n + m + 2** transpositions
- This is provably optimal (minimum possible)
- Uses a different algorithm that coordinates helpers across cycles more efficiently
- See [arXiv:1204.6086](https://arxiv.org/abs/1204.6086)

| m cycles | Keeler: n+2m+(m%2) | Evans optimal: n+m+2 |
|----------|-------------------|----------------------|
| m=1      | n+3               | n+3 (same)           |
| m=2      | n+4               | n+4 (same)           |
| m=3      | n+7               | n+5                  |
| m=4      | n+8               | n+6                  |

---

## Formal Statement for Lean

```lean
theorem futurama_theorem
  {α : Type*} [DecidableEq α] [Fintype α]
  (π : Equiv.Perm α)
  (x y : α') -- fresh elements in an extended type α'
  (hx : x ∉ (Finset.univ : Finset α))
  (hy : y ∉ (Finset.univ : Finset α))
  (hxy : x ≠ y) :
  ∃ (swaps : List (α' × α')),
    -- Each swap involves exactly one of x or y
    (∀ s ∈ swaps, s.1 = x ∨ s.1 = y ∨ s.2 = x ∨ s.2 = y) ∧
    (∀ s ∈ swaps, ¬(s.1 = x ∧ s.2 = y) ∧ ¬(s.1 = y ∧ s.2 = x)) ∧
    -- All swaps are distinct
    swaps.Nodup ∧
    -- Composing π with the swaps gives identity on α (and swaps x,y)
    (List.foldl (fun p s => p * Equiv.swap s.1 s.2) π.extend swaps).restrict = 1 := by
  sorry
```

---

## References

- [Futurama Theorem - Infosphere](https://theinfosphere.org/Futurama_theorem) - Original wiki with chalkboard image
- [Cut-the-Knot: Futurama Puzzle](https://www.cut-the-knot.org/Curriculum/Combinatorics/Futurama.shtml) - Detailed lemmas and proof
- [Keeler's Theorem (arXiv:1204.6086)](https://arxiv.org/abs/1204.6086) - Formal paper with optimal algorithms
- [UC San Diego Paper](https://mathweb.ucsd.edu/~revans/keeler2014.pdf) - Published in American Mathematical Monthly (2014)
- [Keeler's Theorem Blog Post](https://luisrguzmanjr.wordpress.com/2012/05/13/keelers-theorem-futurama-theorem-and-products-of-distinct-transpositions/) - Implementation examples

---

## Appendix: The Chalkboard Transcription

From the episode "The Prisoner of Benda":

> First, let π be some k-cycle on [n] = {1...n}; WLOG write
>
> π = (1 2 ... k k+1 ... n)
>     (2 3 ... 1 k+1 ... n)
>
> Let (a, b) represent the transposition that switches the contents of a and b.
> By hypothesis π is generated by DISTINCT switches on [n].
>
> Introduce two "new bodies" {x, y} and write π* = (1 2 ... k k+1 ... n x y)
>                                                  (2 3 ... 1 k+1 ... n x y)
>
> For any i = 1,...k let σ be the (L-to-R) series of switches
>
> σ = (x,1)(x,2)...(x,i)(y,i+1)(y,i+2)...(y,k)(x,i+1)(y,1).
>
> Note each switch exchanges an element of [n] with one of {x,y}, so they're all distinct from the switches within [n] that generated π, and also from (x, y). By routine verification,
>
> π*σ = (1 2 ... n x y)
>       (1 2 ... n y x)
>
> i.e., σ inverts the k-cycle and leaves x and y switched (without performing (x, y)).
>
> NOW let π be an ARBITRARY permutation on [n]; it consists of disjoint (nontrivial) cycles, and each can be inverted as above in sequence, after which x and y can be switched if necessary via (x, y), as was desired.
