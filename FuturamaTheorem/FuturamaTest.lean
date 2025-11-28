/-
Copyright (c) 2025. All rights reserved.
Released under BSD 3-Clause license as described in the file LICENSE.
Authors: Formalization of the Futurama Theorem (Keeler's Theorem)
-/
import FuturamaTheorem.KeelerAlgorithm

-- This is an example/test file, not part of mathlib
set_option linter.style.nativeDecide false

/-!
# The Prisoner of Benda: A Mind-Switching Adventure

## The Episode

In the Futurama episode "The Prisoner of Benda" (Season 6, Episode 10), Professor
Farnsworth invents a mind-switching machine. There's just one catch: **once two
bodies have swapped minds, those same two bodies can NEVER swap again**.

What follows is chaos. Various crew members swap minds for their own reasons,
creating an increasingly tangled web of displaced consciousness.

## The Characters

Our story involves seven members of the Planet Express crew:
-/

namespace FuturamaExample

open KeelerAlgorithm
open Equiv

/-- All characters involved in the mind-swapping adventure. -/
inductive Character
  | Fry          -- Philip J. Fry: the lovable delivery boy from the year 2000
  | Leela        -- Turanga Leela: the one-eyed starship captain
  | Bender       -- Bending Unit 22: the alcoholic robot
  | Amy          -- Amy Wong: the rich intern
  | Professor    -- Professor Hubert Farnsworth: the mad scientist
  | Zoidberg     -- Dr. John Zoidberg: the incompetent lobster doctor
  | Hermes       -- Hermes Conrad: the Jamaican bureaucrat
  | SweetClyde   -- Sweet Clyde Dixon: Harlem Globetrotter and mathematician
  | BubblegumTate -- Bubblegum Tate: Harlem Globetrotter and mathematician
  deriving DecidableEq, Repr

open Character

/-!
## The Chaos Unfolds

The episode begins innocently enough. Professor Farnsworth wants to feel young
again, so he swaps minds with Amy. Bender, always scheming, convinces Amy (in
the Professor's body) to help him swap with the Professor (in Amy's body) so he
can commit crimes without getting caught.

Meanwhile, Fry and Leela have relationship troubles. Leela swaps with Amy (who
is now in Bender's body), and Fry swaps with Zoidberg...

By the time the dust settles, here's the situation:

```
  Person       Mind is in Body
  ─────────────────────────────
  Fry          Bender
  Leela        Amy
  Bender       Hermes
  Amy          Professor
  Professor    Leela
  Zoidberg     Fry
  Hermes       Zoidberg
```

In permutation notation, if σ(person) = body containing that person's mind:
- σ(Fry) = Bender      (Fry's mind is in Bender's body)
- σ(Leela) = Amy       (Leela's mind is in Amy's body)
- σ(Bender) = Hermes   (Bender's mind is in Hermes's body)
- σ(Amy) = Professor   (Amy's mind is in the Professor's body)
- σ(Professor) = Leela (Professor's mind is in Leela's body)
- σ(Zoidberg) = Fry    (Zoidberg's mind is in Fry's body)
- σ(Hermes) = Zoidberg (Hermes's mind is in Zoidberg's body)

This permutation has the cycle structure:
- (Fry → Bender → Hermes → Zoidberg → Fry) — a 4-cycle
- (Leela → Amy → Professor → Leela) — a 3-cycle
-/

/-- The 4-cycle involving Fry, Bender, Hermes, and Zoidberg.

    Following the minds: Fry's mind is in Bender's body, Bender's mind is in
    Hermes's body, Hermes's mind is in Zoidberg's body, Zoidberg's mind is in
    Fry's body.

    As a cycle permutation: Fry → Bender → Hermes → Zoidberg → Fry -/
def cycle1 : List Character := [Fry, Bender, Hermes, Zoidberg]

/-- The 3-cycle involving Leela, Amy, and the Professor.

    Leela's mind is in Amy's body, Amy's mind is in the Professor's body,
    the Professor's mind is in Leela's body.

    As a cycle permutation: Leela → Amy → Professor → Leela -/
def cycle2 : List Character := [Leela, Amy, Professor]

/-- The chaotic mind configuration after all the swaps. -/
def chaos : Perm Character := cycle1.formPerm * cycle2.formPerm

/-!
### Verifying the Permutation

Let's verify that `chaos` does what we claimed. For a cycle `[a, b, c, d]`,
`formPerm` creates the permutation `a → b → c → d → a`.

So `cycle1.formPerm` maps: Fry → Bender → Hermes → Zoidberg → Fry
And `cycle2.formPerm` maps: Leela → Amy → Professor → Leela
-/

-- Verify cycle1: Fry → Bender → Hermes → Zoidberg → Fry
example : cycle1.formPerm Fry = Bender := by native_decide
example : cycle1.formPerm Bender = Hermes := by native_decide
example : cycle1.formPerm Hermes = Zoidberg := by native_decide
example : cycle1.formPerm Zoidberg = Fry := by native_decide

-- Verify cycle2: Leela → Amy → Professor → Leela
example : cycle2.formPerm Leela = Amy := by native_decide
example : cycle2.formPerm Amy = Professor := by native_decide
example : cycle2.formPerm Professor = Leela := by native_decide

-- The chaos permutation combines both cycles
-- Since cycles are disjoint, chaos(x) = cycle1(cycle2(x))
-- For crew in cycle1: chaos(x) = cycle1(x) (since cycle2 fixes them)
-- For crew in cycle2: chaos(x) = cycle2(x) (since cycle1 fixes them)

example : chaos Fry = Bender := by native_decide
example : chaos Bender = Hermes := by native_decide
example : chaos Hermes = Zoidberg := by native_decide
example : chaos Zoidberg = Fry := by native_decide
example : chaos Leela = Amy := by native_decide
example : chaos Amy = Professor := by native_decide
example : chaos Professor = Leela := by native_decide

-- Sweet Clyde and Bubblegum Tate are fixed points (they haven't swapped yet!)
example : chaos SweetClyde = SweetClyde := by native_decide
example : chaos BubblegumTate = BubblegumTate := by native_decide

/-!
## The Problem

Everyone wants their own mind back! But here's the rub:

> "The same two bodies can never swap twice!"

Many of the possible swaps have already been used. The crew needs fresh bodies
that haven't participated in any swaps yet.

## Enter the Harlem Globetrotters

In a stroke of comedic genius, the solution comes from the Harlem Globetrotters
— specifically, **Sweet Clyde** and **Bubblegum Tate**, who are also
accomplished mathematicians.

They explain that by using two fresh people who haven't swapped before, ANY
permutation can be undone!
-/

/-!
## The Solution: Keeler's Algorithm

Ken Keeler, one of the show's writers (who has a PhD in applied mathematics),
devised the algorithm shown on the chalkboard in the episode.

For each cycle, we systematically swap with the helpers to "unwind" the cycle.
The key insight: after processing all cycles, if there's an odd number of
cycles, we need one final swap between the two helpers.

Let's watch the algorithm in action!
-/

section Algorithm

/-- Map each character to a unique Fin 9 index -/
def charToFin : Character → Fin 9
  | Fry          => ⟨0, by omega⟩
  | Leela        => ⟨1, by omega⟩
  | Bender       => ⟨2, by omega⟩
  | Amy          => ⟨3, by omega⟩
  | Professor    => ⟨4, by omega⟩
  | Zoidberg     => ⟨5, by omega⟩
  | Hermes       => ⟨6, by omega⟩
  | SweetClyde   => ⟨7, by omega⟩
  | BubblegumTate => ⟨8, by omega⟩

/-- The cycles as lists of Fin 9, using charToFin for clarity -/
def cycle1Fin : List (Fin 9) :=
  [charToFin Fry, charToFin Bender, charToFin Hermes, charToFin Zoidberg]

def cycle2Fin : List (Fin 9) :=
  [charToFin Leela, charToFin Amy, charToFin Professor]

/-- The chaotic permutation on Fin 9 -/
def chaosFin : Perm (Fin 9) := cycle1Fin.formPerm * cycle2Fin.formPerm

/-- Our helpers: x = Sweet Clyde (7), y = Bubblegum Tate (8) -/
def x : Fin 9 := charToFin SweetClyde
def y : Fin 9 := charToFin BubblegumTate

-- Establish that the helpers are not in the cycles
theorem x_not_in_cycle1 : x ∉ cycle1Fin := by decide
theorem y_not_in_cycle1 : y ∉ cycle1Fin := by decide
theorem x_not_in_cycle2 : x ∉ cycle2Fin := by decide
theorem y_not_in_cycle2 : y ∉ cycle2Fin := by decide
theorem xy_distinct : x ≠ y := by decide
theorem cycle1_nonempty : cycle1Fin ≠ [] := by decide
theorem cycle2_nonempty : cycle2Fin ≠ [] := by decide
theorem cycle1_len : cycle1Fin.length ≥ 2 := by decide
theorem cycle2_len : cycle2Fin.length ≥ 2 := by decide
theorem cycle1_nodup : cycle1Fin.Nodup := by decide
theorem cycle2_nodup : cycle2Fin.Nodup := by decide

/-- The sequence of swaps to fix the first cycle (the 4-cycle).

    Using split point i=0, the formula gives us:
    - Phase 1: (x, Fry)
    - Phase 2: (y, Bender), (y, Hermes), (y, Zoidberg)
    - Phase 3: (x, Bender)
    - Phase 4: (y, Fry)

    That's 6 swaps for a 4-cycle (k + 2 = 4 + 2 = 6). -/
def swapsForCycle1 : TranspositionSeq (Fin 9) :=
  keelerCycleSwaps cycle1Fin 0 x y
    cycle1_nonempty cycle1_len (by decide)
    x_not_in_cycle1 y_not_in_cycle1 xy_distinct cycle1_nodup

/-- The sequence of swaps to fix the second cycle (the 3-cycle).

    Using split point i=0:
    - Phase 1: (x, Leela)
    - Phase 2: (y, Amy), (y, Professor)
    - Phase 3: (x, Amy)
    - Phase 4: (y, Leela)

    That's 5 swaps for a 3-cycle (k + 2 = 3 + 2 = 5). -/
def swapsForCycle2 : TranspositionSeq (Fin 9) :=
  keelerCycleSwaps cycle2Fin 0 x y
    cycle2_nonempty cycle2_len (by decide)
    x_not_in_cycle2 y_not_in_cycle2 xy_distinct cycle2_nodup

/-- Apply the first cycle's swaps to the chaos -/
def afterCycle1 : Perm (Fin 9) := applySeq chaosFin swapsForCycle1

/-- Apply the second cycle's swaps -/
def afterCycle2 : Perm (Fin 9) := applySeq afterCycle1 swapsForCycle2

/-- Since we have 2 cycles (even), we DON'T need a final (x,y) swap.
    The helpers are already back in their own bodies! -/
def finalResult : Perm (Fin 9) := afterCycle2

/-!
## The Grand Finale: Everyone's Back!

Let's verify that after all the swaps, everyone is in their original body.
-/

/-- Fry is back in Fry's body -/
example : finalResult (charToFin Fry) = charToFin Fry := by native_decide

/-- Leela is back in Leela's body -/
example : finalResult (charToFin Leela) = charToFin Leela := by native_decide

/-- Bender is back in Bender's body -/
example : finalResult (charToFin Bender) = charToFin Bender := by native_decide

/-- Amy is back in Amy's body -/
example : finalResult (charToFin Amy) = charToFin Amy := by native_decide

/-- Professor is back in the Professor's body -/
example : finalResult (charToFin Professor) = charToFin Professor := by native_decide

/-- Zoidberg is back in Zoidberg's body -/
example : finalResult (charToFin Zoidberg) = charToFin Zoidberg := by native_decide

/-- Hermes is back in Hermes's body -/
example : finalResult (charToFin Hermes) = charToFin Hermes := by native_decide

/-- Sweet Clyde is in his own body -/
example : finalResult (charToFin SweetClyde) = charToFin SweetClyde := by native_decide

/-- Bubblegum Tate is in his own body -/
example : finalResult (charToFin BubblegumTate) = charToFin BubblegumTate := by native_decide

/-- **THE GRAND THEOREM**: Everyone is back in their original body! -/
theorem everyone_restored : finalResult = 1 := by native_decide

/-!
## Appendix: The Swap Counts
-/

-- Show the swap sequence lengths
#eval swapsForCycle1.length  -- Should be 6
#eval swapsForCycle2.length  -- Should be 5

-- Verify the total swap count
example : swapsForCycle1.length + swapsForCycle2.length = 11 := by native_decide

end Algorithm

/-!
## The Math Behind the Magic

The total number of swaps used:
- Cycle 1 (4-cycle): 6 swaps
- Cycle 2 (3-cycle): 5 swaps
- Final helper swap: 0 (even number of cycles)
- **Total: 11 swaps**

This matches the formula: for cycles of lengths k₁, k₂, ..., kₙ,
the total number of swaps is:
```
∑(kᵢ + 2) + (n mod 2) = ∑kᵢ + 2n + (n mod 2)
                      = 7 + 4 + 0 = 11
```

## Why Does It Work?

The key insight is that each cycle can be "unwound" independently using the
two helpers. After processing a single k-cycle:
- All k cycle members are back in their original bodies
- The two helpers have swapped exactly once (net effect: swap(x, y))

With an even number of cycles, the helpers swap an even number of times,
canceling out. With an odd number, we need one extra swap at the end.

## Credits

This theorem was created by **Ken Keeler** for the episode. Keeler has a
PhD in applied mathematics from Harvard. The proof shown on the chalkboard
in the episode is mathematically rigorous!

The formal proof in this file demonstrates that Keeler's algorithm works
correctly, restoring all minds to their original bodies.

*"Sweet Clyde, laugh derisively at him!"*
*"HA HA!"*
— Bubblegum Tate and Sweet Clyde
-/

end FuturamaExample
