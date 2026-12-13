# Formal Proofs for Erdős Problem 1111 (Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalizations for
[Erdős Problem 1111](https://www.erdosproblems.com/1111), structured as Palomar Challenge/Solution
pairs depending only on canonical Mathlib (`v4.36.0`), with definitions and statements copied
verbatim from `FormalConjectures/ErdosProblems/1111.lean`
(`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Entries

1. **El-Zahar–Erdős bound $d(3, 3) \le 8$ (`Erdos1111.erdos_1111.variants.three_three`)**:
   - Challenge: `Erdos1111Proofs/ThreeThree/Challenge.lean`
   - Solution: `Erdos1111Proofs/ThreeThree/Solution.lean`
   - Comparator config: `Erdos1111Proofs/ThreeThree/comparator.json`
   - Metadata: `Erdos1111Proofs/ThreeThree/formalization.yaml`
   - Statement: Every finite triangle-free graph `G` with `8 ≤ G.chromaticNumber` contains two
     anticomplete subsets `A, B` with `3 ≤ (G.induce A).chromaticNumber` and
     `3 ≤ (G.induce B).chromaticNumber` (El-Zahar & Erdős, 1985).

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

All proved theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
