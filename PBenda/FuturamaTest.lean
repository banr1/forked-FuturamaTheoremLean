/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalization of the Futurama Theorem (Keeler's Theorem)
-/
import PBenda.KeelerAlgorithm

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

/-- The Planet Express crew members involved in the mind-swapping chaos. -/
inductive CrewMember
  | Fry        -- Philip J. Fry: the lovable delivery boy from the year 2000
  | Leela      -- Turanga Leela: the one-eyed starship captain
  | Bender     -- Bending Unit 22: the alcoholic robot
  | Amy        -- Amy Wong: the rich intern
  | Professor  -- Professor Hubert Farnsworth: the mad scientist
  | Zoidberg   -- Dr. John Zoidberg: the incompetent lobster doctor
  | Hermes     -- Hermes Conrad: the Jamaican bureaucrat
  deriving DecidableEq, Repr

open CrewMember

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
  Body         Contains Mind
  ─────────────────────────────
  Fry          Zoidberg
  Leela        Professor
  Bender       Fry
  Amy          Leela
  Professor    Amy
  Zoidberg     Hermes
  Hermes       Bender
```

In permutation notation, if σ(body) = mind currently in that body:
- σ(Fry) = Zoidberg
- σ(Leela) = Professor
- σ(Bender) = Fry
- σ(Amy) = Leela
- σ(Professor) = Amy
- σ(Zoidberg) = Hermes
- σ(Hermes) = Bender

This permutation has the cycle structure:
- (Fry → Bender → Hermes → Zoidberg → Fry) — a 4-cycle
- (Leela → Amy → Professor → Leela) — a 3-cycle
-/

/-- The 4-cycle involving Fry, Bender, Hermes, and Zoidberg.

    Following the minds: Fry's mind is in Bender's body, Bender's mind is in
    Hermes's body, Hermes's mind is in Zoidberg's body, Zoidberg's mind is in
    Fry's body.

    As a cycle permutation: Fry → Bender → Hermes → Zoidberg → Fry -/
def cycle1 : List CrewMember := [Fry, Bender, Hermes, Zoidberg]

/-- The 3-cycle involving Leela, Amy, and the Professor.

    Leela's mind is in Amy's body, Amy's mind is in the Professor's body,
    the Professor's mind is in Leela's body.

    As a cycle permutation: Leela → Amy → Professor → Leela -/
def cycle2 : List CrewMember := [Leela, Amy, Professor]

/-- The chaotic mind configuration after all the swaps. -/
def chaos : Perm CrewMember := cycle1.formPerm * cycle2.formPerm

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

/-- Sweet Clyde Dixon: Harlem Globetrotter and mathematician.
    One of our two helpers. -/
def SweetClyde : Fin 9 := ⟨7, by omega⟩

/-- Bubblegum Tate: Harlem Globetrotter and mathematician.
    Our second helper. -/
def BubblegumTate : Fin 9 := ⟨8, by omega⟩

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

/-- We work with Fin 9 to have a finite type:
    0-6 = crew members, 7 = Sweet Clyde, 8 = Bubblegum Tate -/
def crewToFin : CrewMember → Fin 9
  | Fry       => ⟨0, by omega⟩
  | Leela     => ⟨1, by omega⟩
  | Bender    => ⟨2, by omega⟩
  | Amy       => ⟨3, by omega⟩
  | Professor => ⟨4, by omega⟩
  | Zoidberg  => ⟨5, by omega⟩
  | Hermes    => ⟨6, by omega⟩

/-- The cycles as lists of Fin 9 -/
def cycle1Fin : List (Fin 9) := [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨6, by omega⟩, ⟨5, by omega⟩]
def cycle2Fin : List (Fin 9) := [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]

/-- The chaotic permutation on Fin 9 -/
def chaosFin : Perm (Fin 9) := cycle1Fin.formPerm * cycle2Fin.formPerm

/-- Our helpers: x = Sweet Clyde (7), y = Bubblegum Tate (8) -/
def x : Fin 9 := ⟨7, by omega⟩
def y : Fin 9 := ⟨8, by omega⟩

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
example : finalResult ⟨0, by omega⟩ = ⟨0, by omega⟩ := by native_decide

/-- Leela is back in Leela's body -/
example : finalResult ⟨1, by omega⟩ = ⟨1, by omega⟩ := by native_decide

/-- Bender is back in Bender's body -/
example : finalResult ⟨2, by omega⟩ = ⟨2, by omega⟩ := by native_decide

/-- Amy is back in Amy's body -/
example : finalResult ⟨3, by omega⟩ = ⟨3, by omega⟩ := by native_decide

/-- Professor is back in the Professor's body -/
example : finalResult ⟨4, by omega⟩ = ⟨4, by omega⟩ := by native_decide

/-- Zoidberg is back in Zoidberg's body -/
example : finalResult ⟨5, by omega⟩ = ⟨5, by omega⟩ := by native_decide

/-- Hermes is back in Hermes's body -/
example : finalResult ⟨6, by omega⟩ = ⟨6, by omega⟩ := by native_decide

/-- Sweet Clyde is in his own body -/
example : finalResult ⟨7, by omega⟩ = ⟨7, by omega⟩ := by native_decide

/-- Bubblegum Tate is in his own body -/
example : finalResult ⟨8, by omega⟩ = ⟨8, by omega⟩ := by native_decide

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
