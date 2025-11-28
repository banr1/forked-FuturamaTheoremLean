# FuturamaTheoremLean

Formalization of the **Futurama Theorem** (Keeler's Theorem) in Lean 4 with Mathlib.

> ⚠️ **Disclaimer**: This formalization was entirely "vibe-coded" with [Claude](https://claude.ai) (Anthropic's AI assistant). While the proofs compile and pass Lean's type checker, the definitions and theorem statements may contain subtle errors or fail to accurately capture the intended mathematical result. Use with appropriate skepticism and please report any issues!

## The Theorem

Any permutation σ can be restored to the identity using a sequence of **distinct transpositions**, where each transposition involves at least one of two fresh helper elements x, y.

Created by Ken Keeler (PhD in applied mathematics) for the Futurama episode "The Prisoner of Benda" (Season 6, Episode 10).

## Build

```bash
lake build
```

## Tests

Run property-based tests (using [Plausible](https://github.com/leanprover-community/plausible)):

```bash
lake build FuturamaTheoremTest
```

The tests verify algorithm correctness on random permutations before the formal proofs existed.

## Structure

- `FuturamaTheorem/KeelerAlgorithm.lean` — Core algorithm and main theorem (fully proven)
- `FuturamaTheorem/OptimalityTheorems.lean` — Transposition count bounds (stubs)
- `FuturamaTheorem/FuturamaTest.lean` — Literate example with Futurama characters
- `FuturamaTheorem/KeelerAlgorithmTest.lean` — Property-based tests
- `FuturamaTheorem/README.md` — Complete documentation of all definitions and proofs

See `CLAUDE.md` for detailed project documentation.

## References

- [Futurama Theorem - Infosphere](https://theinfosphere.org/Futurama_theorem)
- Evans, Huang, Nguyen, "Keeler's Theorem and Products of Distinct Transpositions", American Mathematical Monthly 121 (2014). [arXiv:1204.6086](https://arxiv.org/abs/1204.6086)
