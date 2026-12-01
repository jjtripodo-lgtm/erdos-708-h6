# Erdős #708: the coefficient-six interval product bound

For a finite set of n distinct positive integers bounded by M, every signed
interval of M consecutive integers contains a subset of at most
**6n + π(12n)** integers whose product is divisible by the product of the
original set. The coefficient-two conjecture is not resolved.

[Companion preprint](https://hexagonmath.org/2611.01306v1) · [Palomar verification](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000080&version=1) · [MathWorld reference](https://mathworld.wolfram.com/Erdos-SuranyiIntervalProductProblem.html). MathWorld reports the bound and the Lean proof; the reference is not a peer-review determination.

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

## Proof provenance

The coefficient-six cover was written up on 13 October 2026 in John
Tripodo’s private, AI-assisted lab note “Candidate universal H6 by exact-valuation annuli and
monotone band packing” (an unpublished proof candidate), before this Lean
formalization. Its expanded exposition is the companion manuscript *A
coefficient-six bound for the Erdős–Surányi interval product problem* (28
November 2026 draft). The manuscript's certificate appendix, “Numerical
budget for the annulus proof,” is the written supplement referred to in this
project. It is an appendix to that manuscript, not an independent earlier
publication. The November Lean development formalizes the October
argument, with a different rational tail estimate of the same scope.
