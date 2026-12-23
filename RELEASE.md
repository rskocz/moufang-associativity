# The associativity probability of a finite Moufang loop · v2.0.0

**Robert Skoczylas · Preprint v2 · 24 December 2026**

This version gives an unconditional Lean 4 proof of the sharp $43/64$ bound for every finite nonassociative Moufang loop, with equality exactly when the quotient by the nucleus is $C_2^3$.

[Read the paper](https://github.com/rskocz/moufang-associativity/releases/download/v2.0.0/Moufang-Preprint-v2.pdf) · [Read the four-page proof guide](https://github.com/rskocz/moufang-associativity/blob/v2.0.0/paper/Moufang-Route-B.pdf) · [Inspect the formal statement](https://github.com/rskocz/moufang-associativity/blob/v2.0.0/verification/moufang_assoc/TableCheck.lean)

## Changes since v1

- The triality construction and the factor-orbit argument are proved in Lean. Sections 6–8 use reflections and a count on graph blocks to resolve the remaining case without the Paige classification.
- The theorem `moufang_associativity` starts from a finite multiplication table with a unit, bijective translations, one Moufang law and a witness to nonassociativity. It proves the bound and both directions of equality. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.
- A fresh source build reproduced both proof exports byte for byte. Lean's kernel and Nanoda accepted both. Nanoda checked 16,462 declarations for the single-theorem export and 27,541 for the wider research export.

## Files

- `Moufang-Preprint-v2.pdf` is the 20-page paper. The appendix describes AI contributions, verification and the relationship between the paper and the formalisation.
- `Moufang-Preprint-Source-v2.zip` contains the single-file LaTeX source and build instructions.
- `Moufang-GitHub-v2.zip` includes the paper, Lean sources, proof exports, checksums, scripts and logs. See the [verification instructions](https://github.com/rskocz/moufang-associativity/blob/v2.0.0/verification/README.md) to replay the proof without building Mathlib.

The paper awaits peer review. The [first release](https://github.com/rskocz/moufang-associativity/releases/tag/v1.0.0) remains available with the earlier argument and conditional formalisation.
