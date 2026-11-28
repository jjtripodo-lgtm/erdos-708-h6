# Erdős #708: the coefficient-six interval product bound

For a finite set of n distinct positive integers bounded by M, every signed
interval of M consecutive integers contains a subset of at most
**6n + π(12n)** integers whose product is divisible by the product of the
original set. The coefficient-two conjecture is not resolved.

- Statement of record: Erdos708.cover_six, in Challenge.lean.
- Proof of that exact statement: Solution.lean.
- Original frozen proof and the real-weight hinge:
  Erdos708.H6Unconditional.original_cover_six and
  Erdos708.H6Unconditional.nested_hinge_six.
- Arithmetic: H6Finite covers the finite band; H6PriceTags combines it
  with a proved majorant below 1/4500 for all remaining scales.
- Aggregation: H6LocalKeyFramework retains negative interval payments and
  uses each actual prime-power key no more than once at a target site.
- Lean and Mathlib are pinned in lean-toolchain and lake-manifest.json.

On a full supported Lean installation, fetch the pinned Mathlib cache using
Lake, run lake build, then run lake comparator --config comparator.json.
The Challenge file intentionally omits the proof so Comparator can compare
the statement with Solution; it is not imported into Solution. The proof
uses only the standard axioms propext, Classical.choice and Quot.sound.

This is an AI-assisted result under John Tripodo’s direction. No external
human referee report or Palomar verdict is claimed in this source snapshot.
The mathematical approach builds on the shifted-hinge and LP framework
credited in formalization.yaml and the companion paper.
