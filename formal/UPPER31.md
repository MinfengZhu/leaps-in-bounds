# A Lean certificate for R(3,3,4) ≤ 31

The entry point is [ThreeColorUpper31.lean](LeapsInBounds/Proofs/ThreeColorUpper31.lean).
The theorem `LeapsInBounds.Proofs.ThreeColorRamseyRecurrence.upper31`
has type `LeapsInBounds.ThreeColorRamsey.UpperBound 3 3 4 31`. It uses
the statement from Leaps in Bounds at d4b1ebb712e0ac5fd8f25950d4087c16396db77d.

## Reproduction

Use the pinned Lean 4.36.0 toolchain, Python 3 and the locked Mathlib
dependencies. Run these commands from the repository root.

```sh
cd formal
lake exe cache get
LEAN_NUM_THREADS=4 REPLAY_JOBS=2 python3 check31.py
```

This is a substantial computation. Adjust the two worker counts to suit
available memory. A single worker can use over 10 GiB. The SAT proof
generators invoke the CaDiCaL executable distributed with Lean.
The kernel checks the generated proof terms. The integer inequalities
use kernel reduction.

The checker builds the target and checks its type against the repository's
statement. It traverses the theorem dependencies to reject axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. It then replays each proof
module against its imports using Lean's kernel. Replay jobs run separately
so that their memory is released when they finish. The relevant functions
come from LeanChecker and the repository's scripts/check_lean.lean.

## Proof outline

Assume a coloring on 31 vertices avoids both triangles and the green
four-clique. Each red and blue degree is at most 8. Green neighborhoods
have size 14 to 16 and contain no monochromatic triangle.

* ThreeColorFlag and ThreeColorFlag31 distribute sums of squares over
  six-element sets. Fix an ordered quadruple and an integer function on
  the remaining 27 vertices. Each unordered pair of extensions contributes
  the two squares plus 52 times the product. Summing gives 26 times the
  square of the sum. The pricing argument combines this nonnegativity
  with the degree, edge and neighborhood inequalities.
* ThreeColorFlagEdges verifies the edge estimates. ThreeColor31Links
  proves the green neighborhood estimate. It uses the three-color
  classifications, projects each coloring onto the distinguished color
  and checks the sum over five-subsets for 68 graph masks across the
  three orders. Several classification modules retain names from work
  on the case of 30 vertices. The proof assumes no upper bound of 30.
* ThreeColorSixSound and ThreeColorSixCover certify a branching search
  on the 15 edges. Choose a lexicographically least labeling. Each
  discarded prefix has a forbidden clique or a permutation witnessing
  a smaller labeling. The remaining leaves are in the 6,084-entry
  catalog. ThreeColorSixChecks verifies the local inequality on every
  entry with the integer factors in ThreeColorSixFactor.
* ThreeColorSixGram, ThreeColorSixTransport and ThreeColorSixFinish
  transfer those computations to arbitrary six-subsets, including all
  360 ordered roots on each set. The resulting contradiction proves the
  unconditional upper bound.

OpenAI Codex developed the proof using a numerical search for weights
followed by exact integer checks. Reproducing the numerical search is
unnecessary for verifying the theorem.
