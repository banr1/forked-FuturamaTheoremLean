/-
Copyright (c) 2025. All rights reserved.
Released under BSD 3-Clause license as described in the file LICENSE.
Authors: Formalization of the Futurama Theorem (Keeler's Theorem)
-/
import FuturamaTheorem.KeelerAlgorithm
import Plausible

/-!
# Property-Based Tests for the Keeler Algorithm

This file uses Plausible for randomized property testing of `keelerCycleSwaps`.

**Note on sorry warnings**: The `plausible` tactic closes goals with `sorry` internally
when it cannot find a counterexample. This is expected behavior for property-based testing.
The "declaration uses 'sorry'" warnings indicate successful tests, not proof gaps.
-/

namespace KeelerAlgorithm.Test

open KeelerAlgorithm
open Equiv
open Plausible

/-! ## Run algorithm with explicit proofs -/

/-- Run the algorithm for cycle [0..k-1] with given split point. -/
def runForParams (k : Nat) (splitIdx : Nat) (hk : k ≥ 2) (hsplit : splitIdx < k - 1) :
    TranspositionSeq Nat :=
  have h1 : (List.range k) ≠ [] :=
    List.range_ne_nil.mpr (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hk))
  have h2 : (List.range k).length ≥ 2 := by simp only [List.length_range]; exact hk
  have h3 : splitIdx < (List.range k).length - 1 := by simp only [List.length_range]; exact hsplit
  have h4 : k ∉ (List.range k) := List.not_mem_range_self
  have h5 : k + 1 ∉ (List.range k) := fun h => by simp only [List.mem_range] at h; omega
  have h6 : k ≠ k + 1 := by omega
  keelerCycleSwaps (List.range k) splitIdx k (k + 1) h1 h2 h3 h4 h5 h6 List.nodup_range

/-! ## Properties -/

def prop_length (k splitIdx : Nat) (hk : k ≥ 2) (hsplit : splitIdx < k - 1) : Bool :=
  (runForParams k splitIdx hk hsplit).length = k + 2

def prop_helpers (k splitIdx : Nat) (hk : k ≥ 2) (hsplit : splitIdx < k - 1) : Bool :=
  (runForParams k splitIdx hk hsplit).all fun t => k ∈ t ∨ (k + 1) ∈ t

def prop_distinct (k splitIdx : Nat) (hk : k ≥ 2) (hsplit : splitIdx < k - 1) : Bool :=
  (runForParams k splitIdx hk hsplit).Nodup

def prop_no_xy (k splitIdx : Nat) (hk : k ≥ 2) (hsplit : splitIdx < k - 1) : Bool :=
  s(k, k + 1) ∉ runForParams k splitIdx hk hsplit

def prop_result (k splitIdx : Nat) (hk : k ≥ 2) (hsplit : splitIdx < k - 1) : Bool :=
  let seq := runForParams k splitIdx hk hsplit
  let cycle := List.range k
  let result := applySeq cycle.formPerm seq
  let expected := swap k (k + 1)
  (cycle ++ [k, k + 1]).all fun e => result e = expected e

/-! ## Plausible Tests -/

-- Test length property
example : ∀ (kRaw splitRaw : Nat),
    let k := kRaw % 10 + 2
    let splitIdx := splitRaw % (k - 1)
    prop_length k splitIdx (by omega) (Nat.mod_lt splitRaw (by omega)) := by
  plausible

-- Test helpers property
example : ∀ (kRaw splitRaw : Nat),
    let k := kRaw % 10 + 2
    let splitIdx := splitRaw % (k - 1)
    prop_helpers k splitIdx (by omega) (Nat.mod_lt splitRaw (by omega)) := by
  plausible

-- Test distinct property
example : ∀ (kRaw splitRaw : Nat),
    let k := kRaw % 10 + 2
    let splitIdx := splitRaw % (k - 1)
    prop_distinct k splitIdx (by omega) (Nat.mod_lt splitRaw (by omega)) := by
  plausible

-- Test no (x,y) swap property
example : ∀ (kRaw splitRaw : Nat),
    let k := kRaw % 10 + 2
    let splitIdx := splitRaw % (k - 1)
    prop_no_xy k splitIdx (by omega) (Nat.mod_lt splitRaw (by omega)) := by
  plausible

-- Test result property (the critical one!)
example : ∀ (kRaw splitRaw : Nat),
    let k := kRaw % 10 + 2
    let splitIdx := splitRaw % (k - 1)
    prop_result k splitIdx (by omega) (Nat.mod_lt splitRaw (by omega)) := by
  plausible

/-! ## Debug -/

def debugCase (k splitIdx : Nat) (hk : k ≥ 2) (hsplit : splitIdx < k - 1) : IO Unit := do
  let seq := runForParams k splitIdx hk hsplit
  let cycle := List.range k
  let result := applySeq cycle.formPerm seq
  let expected := swap k (k + 1)
  IO.println s!"k={k}, split={splitIdx}"
  IO.println s!"Length: {seq.length} (expected {k + 2})"
  IO.println s!"Helpers: {prop_helpers k splitIdx hk hsplit}"
  IO.println s!"Distinct: {prop_distinct k splitIdx hk hsplit}"
  IO.println s!"No (x,y): {prop_no_xy k splitIdx hk hsplit}"
  IO.println s!"Result: {prop_result k splitIdx hk hsplit}"
  for e in cycle ++ [k, k + 1] do
    IO.println s!"  {e} → {result e} (expected {expected e})"

-- Small cases
#eval debugCase 2 0 (by omega) (by omega)
#eval debugCase 3 0 (by omega) (by omega)
#eval debugCase 3 1 (by omega) (by omega)

/-! ## Exhaustive testing at larger sizes -/

def testAllSplitPoints (k : Nat) (hk : k ≥ 2) : IO Unit := do
  IO.println s!"Testing k={k} with all split points 0..{k-2}:"
  let mut allPassed := true
  for i in [0:k-1] do
    if hi : i < k - 1 then
      let passed := prop_length k i hk hi && prop_helpers k i hk hi &&
                    prop_distinct k i hk hi && prop_no_xy k i hk hi &&
                    prop_result k i hk hi
      if !passed then
        allPassed := false
        IO.println s!"  FAILED at split={i}"
  if allPassed then
    IO.println s!"  All {k-1} split points passed ✓"

-- Test larger cycles
#eval testAllSplitPoints 5 (by omega)
#eval testAllSplitPoints 10 (by omega)
#eval testAllSplitPoints 20 (by omega)
#eval testAllSplitPoints 50 (by omega)
#eval testAllSplitPoints 100 (by omega)

/-! ## Stress test with Plausible at larger sizes -/

-- Test with larger k values (up to 50)
example : ∀ (kRaw splitRaw : Nat),
    let k := kRaw % 49 + 2  -- k ∈ [2, 50]
    let splitIdx := splitRaw % (k - 1)
    prop_result k splitIdx (by omega) (Nat.mod_lt splitRaw (by omega)) := by
  plausible

/-! ## Multi-Cycle Tests -/

/-- Compute the permutation for multiple disjoint cycles -/
def multiCyclePerm (cycles : List (List Nat)) : Perm Nat :=
  cycles.foldl (fun acc c => acc * c.formPerm) 1

/-- Apply Keeler fix to a single cycle and return the result permutation -/
def fixOneCycle (current : Perm Nat) (cycle : List Nat) (x y : Nat)
    (h_nonempty : cycle ≠ []) (h_len : cycle.length ≥ 2) (h_nodup : cycle.Nodup)
    (hx : x ∉ cycle) (hy : y ∉ cycle) (hxy : x ≠ y) : Perm Nat :=
  let seq := keelerCycleSwaps cycle 0 x y h_nonempty h_len (by omega) hx hy hxy h_nodup
  applySeq current seq

/-- Test: Two disjoint 2-cycles (even number of cycles) -/
def testTwoCycles : IO Unit := do
  let c1 := [0, 1]
  let c2 := [2, 3]
  let x := 10
  let y := 11
  let σ := c1.formPerm * c2.formPerm
  -- Fix first cycle
  let after1 := fixOneCycle σ c1 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  -- Fix second cycle
  let after2 := fixOneCycle after1 c2 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  -- Even cycles: no final (x,y) swap needed
  let result := after2
  let allElems := [0, 1, 2, 3, x, y]
  let isIdentity := allElems.all fun e => result e = e
  IO.println s!"Two 2-cycles [0,1], [2,3], x=10, y=11"
  IO.println s!"  Result is identity: {isIdentity}"
  for e in allElems do
    IO.println s!"    {e} → {result e}"

/-- Test: Three disjoint 2-cycles (odd number of cycles) -/
def testThreeCycles : IO Unit := do
  let c1 := [0, 1]
  let c2 := [2, 3]
  let c3 := [4, 5]
  let x := 10
  let y := 11
  let σ := c1.formPerm * c2.formPerm * c3.formPerm
  -- Fix each cycle
  let after1 := fixOneCycle σ c1 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  let after2 := fixOneCycle after1 c2 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  let after3 := fixOneCycle after2 c3 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  -- Odd cycles: need final (x,y) swap
  let result := after3 * swap x y
  let allElems := [0, 1, 2, 3, 4, 5, x, y]
  let isIdentity := allElems.all fun e => result e = e
  IO.println s!"Three 2-cycles [0,1], [2,3], [4,5], x=10, y=11"
  IO.println s!"  Result is identity: {isIdentity}"
  for e in allElems do
    IO.println s!"    {e} → {result e}"

/-- Test: Mixed cycle sizes (2-cycle and 3-cycle) -/
def testMixedCycles : IO Unit := do
  let c1 := [0, 1, 2]  -- 3-cycle
  let c2 := [3, 4]     -- 2-cycle
  let x := 10
  let y := 11
  let σ := c1.formPerm * c2.formPerm
  -- Fix each cycle
  let after1 := fixOneCycle σ c1 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  let after2 := fixOneCycle after1 c2 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  -- Even cycles: no final swap
  let result := after2
  let allElems := [0, 1, 2, 3, 4, x, y]
  let isIdentity := allElems.all fun e => result e = e
  IO.println s!"Mixed: 3-cycle [0,1,2] + 2-cycle [3,4], x=10, y=11"
  IO.println s!"  Result is identity: {isIdentity}"
  for e in allElems do
    IO.println s!"    {e} → {result e}"

#eval testTwoCycles
#eval testThreeCycles
#eval testMixedCycles

/-! ## Plausible Tests for Multi-Cycle -/

/-- Generate disjoint cycles from parameters using fold.
    Given numCycles and a base size, creates cycles of sizes 2, 3, 2, 3, ...
    starting from element 0. -/
def generateCycles (numCycles : Nat) (baseSizeRaw : Nat) : List (List Nat) :=
  let baseSize := baseSizeRaw % 3 + 2  -- cycle sizes alternate between 2-4
  let (cycles, _) := (List.range numCycles).foldl
    (fun (acc, nextElem) i =>
      let size := if i % 2 = 0 then baseSize else baseSize + 1
      let cycle := (List.range size).map (· + nextElem)
      (acc ++ [cycle], nextElem + size))
    ([], 0)
  cycles

/-- Compute max element in all cycles -/
def maxElemInCycles (cycles : List (List Nat)) : Nat :=
  cycles.foldl (fun acc c => max acc (c.foldl max 0)) 0

/-- Apply the Keeler fix to multiple cycles, returning the final permutation.
    Uses fold to avoid mutable state. -/
def applyMultiCycleFix (σ : Perm Nat) (cycles : List (List Nat)) (x y : Nat)
    (hxy : x ≠ y) : Perm Nat :=
  cycles.foldl (fun current cycle =>
    if h_len : cycle.length ≥ 2 then
      if h_nonempty : cycle ≠ [] then
        if h_nodup : cycle.Nodup then
          if hx : x ∉ cycle then
            if hy : y ∉ cycle then
              have hsplit : 0 < cycle.length - 1 := by omega
              let seq := keelerCycleSwaps cycle 0 x y
                h_nonempty h_len hsplit hx hy hxy h_nodup
              applySeq current seq
            else current
          else current
        else current
      else current
    else current) σ

/-- Test multi-cycle algorithm for generated cycles -/
def testGeneratedCycles (numCyclesRaw baseSizeRaw : Nat) : Bool :=
  let numCycles := numCyclesRaw % 5 + 1  -- 1 to 5 cycles
  let cycles := generateCycles numCycles baseSizeRaw
  let maxElem := maxElemInCycles cycles
  let x := maxElem + 10
  let y := maxElem + 11
  have hxy : x ≠ y := by omega
  -- Build permutation
  let σ := multiCyclePerm cycles
  -- Apply fix to each cycle using fold
  let afterFixes := applyMultiCycleFix σ cycles x y hxy
  -- Apply final swap if odd number of cycles
  let result := if numCycles % 2 = 1 then afterFixes * swap x y else afterFixes
  -- Check result is identity on all elements
  let allElems := cycles.flatten ++ [x, y]
  allElems.all fun e => result e = e

/-- Property test: multi-cycle algorithm produces identity -/
example : ∀ (numCyclesRaw baseSizeRaw : Nat),
    testGeneratedCycles numCyclesRaw baseSizeRaw := by
  plausible

/-- Helper: prove that (· + n) is injective -/
theorem add_right_injective (n : Nat) : Function.Injective (· + n : Nat → Nat) :=
  fun _ _ h => Nat.add_right_cancel h

/-- More focused test: specifically test 2 cycles (even) -/
def testTwoCyclesParam (size1Raw size2Raw : Nat) : Bool :=
  let size1 := size1Raw % 8 + 2  -- 2-9
  let size2 := size2Raw % 8 + 2  -- 2-9
  let c1 := List.range size1
  let c2 := (List.range size2).map (· + size1)
  let x := size1 + size2 + 10
  let y := size1 + size2 + 11
  -- Establish facts about c1 (using change to unfold let bindings)
  have h1_ne : c1 ≠ [] := List.range_ne_nil.mpr (by omega : size1 ≠ 0)
  have h1_len : c1.length ≥ 2 := by change (List.range size1).length ≥ 2; simp; omega
  have h1_nodup : c1.Nodup := List.nodup_range
  have hx1 : x ∉ c1 := by change x ∉ List.range size1; simp [List.mem_range]; omega
  have hy1 : y ∉ c1 := by change y ∉ List.range size1; simp [List.mem_range]; omega
  -- Establish facts about c2
  have h2_ne : c2 ≠ [] := by
    change (List.range size2).map (· + size1) ≠ []
    simp [List.map_eq_nil_iff]
    omega
  have h2_len : c2.length ≥ 2 := by
    change ((List.range size2).map (· + size1)).length ≥ 2
    simp [List.length_map, List.length_range]
    omega
  have h2_nodup : c2.Nodup := List.Nodup.map (add_right_injective size1) List.nodup_range
  have hx2 : x ∉ c2 := by
    change x ∉ (List.range size2).map (· + size1)
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro a _ heq; omega
  have hy2 : y ∉ c2 := by
    change y ∉ (List.range size2).map (· + size1)
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro a _ heq; omega
  have hxy : x ≠ y := by omega
  -- Build permutation and apply fixes
  let σ := c1.formPerm * c2.formPerm
  let seq1 := keelerCycleSwaps c1 0 x y h1_ne h1_len (by omega) hx1 hy1 hxy h1_nodup
  let after1 := applySeq σ seq1
  let seq2 := keelerCycleSwaps c2 0 x y h2_ne h2_len (by omega) hx2 hy2 hxy h2_nodup
  let result := applySeq after1 seq2
  -- Even cycles, no final swap
  let allElems := c1 ++ c2 ++ [x, y]
  allElems.all fun e => result e = e

example : ∀ (size1Raw size2Raw : Nat), testTwoCyclesParam size1Raw size2Raw := by
  plausible

/-- Test 3 cycles (odd) -/
def testThreeCyclesParam (size1Raw size2Raw size3Raw : Nat) : Bool :=
  let size1 := size1Raw % 5 + 2  -- 2-6
  let size2 := size2Raw % 5 + 2
  let size3 := size3Raw % 5 + 2
  let c1 := List.range size1
  let c2 := (List.range size2).map (· + size1)
  let c3 := (List.range size3).map (· + (size1 + size2))  -- parentheses for associativity
  let x := size1 + size2 + size3 + 10
  let y := size1 + size2 + size3 + 11
  -- Establish facts about c1
  have h1_ne : c1 ≠ [] := List.range_ne_nil.mpr (by omega : size1 ≠ 0)
  have h1_len : c1.length ≥ 2 := by change (List.range size1).length ≥ 2; simp; omega
  have h1_nodup : c1.Nodup := List.nodup_range
  have hx1 : x ∉ c1 := by change x ∉ List.range size1; simp [List.mem_range]; omega
  have hy1 : y ∉ c1 := by change y ∉ List.range size1; simp [List.mem_range]; omega
  -- Establish facts about c2
  have h2_ne : c2 ≠ [] := by
    change (List.range size2).map (· + size1) ≠ []
    simp [List.map_eq_nil_iff]; omega
  have h2_len : c2.length ≥ 2 := by
    change ((List.range size2).map (· + size1)).length ≥ 2
    simp [List.length_map, List.length_range]; omega
  have h2_nodup : c2.Nodup := List.Nodup.map (add_right_injective size1) List.nodup_range
  have hx2 : x ∉ c2 := by
    change x ∉ (List.range size2).map (· + size1)
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro a _ heq; omega
  have hy2 : y ∉ c2 := by
    change y ∉ (List.range size2).map (· + size1)
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro a _ heq; omega
  -- Establish facts about c3
  have h3_ne : c3 ≠ [] := by
    change (List.range size3).map (· + (size1 + size2)) ≠ []
    simp [List.map_eq_nil_iff]; omega
  have h3_len : c3.length ≥ 2 := by
    change ((List.range size3).map (· + (size1 + size2))).length ≥ 2
    simp [List.length_map, List.length_range]; omega
  have h3_nodup : c3.Nodup :=
    List.Nodup.map (add_right_injective (size1 + size2)) List.nodup_range
  have hx3 : x ∉ c3 := by
    change x ∉ (List.range size3).map (· + (size1 + size2))
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro a _ heq; omega
  have hy3 : y ∉ c3 := by
    change y ∉ (List.range size3).map (· + (size1 + size2))
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro a _ heq; omega
  have hxy : x ≠ y := by omega
  -- Build permutation and apply fixes
  let σ := c1.formPerm * c2.formPerm * c3.formPerm
  let seq1 := keelerCycleSwaps c1 0 x y h1_ne h1_len (by omega) hx1 hy1 hxy h1_nodup
  let after1 := applySeq σ seq1
  let seq2 := keelerCycleSwaps c2 0 x y h2_ne h2_len (by omega) hx2 hy2 hxy h2_nodup
  let after2 := applySeq after1 seq2
  let seq3 := keelerCycleSwaps c3 0 x y h3_ne h3_len (by omega) hx3 hy3 hxy h3_nodup
  let after3 := applySeq after2 seq3
  -- Odd cycles: need final swap
  let result := after3 * swap x y
  let allElems := c1 ++ c2 ++ c3 ++ [x, y]
  allElems.all fun e => result e = e

example : ∀ (size1Raw size2Raw size3Raw : Nat),
    testThreeCyclesParam size1Raw size2Raw size3Raw := by
  plausible

end KeelerAlgorithm.Test
