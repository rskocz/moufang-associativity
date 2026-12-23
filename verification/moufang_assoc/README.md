# MoufangAssoc

The [v2 preprint](../../paper/Moufang-Preprint-v2.pdf) gives the sharp bound and the equality criterion for all finite nonassociative Moufang loops. Start with [TableCheck.lean](TableCheck.lean) to read the assumptions and the literal triple count. For the quotient formulation, see [RouteBComplete.lean](RouteBComplete.lean).

## The proof in version 2

| Section | Main files |
|---|---|
| 1–5 | Original library below, [Enveloping](Enveloping.lean), [Orbits](Orbits.lean), [Reduction](Reduction.lean) |
| 6 | [Reflections](Reflections.lean), [ClassGraph](ClassGraph.lean), [OneFibre](OneFibre.lean), [NoCore](NoCore.lean), [FibreQuarter](FibreQuarter.lean), [FibreSeparation](FibreSeparation.lean), [FibreEighth](FibreEighth.lean) |
| 7 | [Saturation](Saturation.lean), [StrongTriangle](StrongTriangle.lean), [Weighted](Weighted.lean), [TwoThirds](TwoThirds.lean) |
| 8 | [BinaryBlocks](BinaryBlocks.lean), [ChangeSpread](ChangeSpread.lean), [FullBlock](FullBlock.lean), [ChangeHalf](ChangeHalf.lean), [FullQuarter](FullQuarter.lean), [BlockContradiction](BlockContradiction.lean) |
| 9 | [RouteBComplete](RouteBComplete.lean), [TableCheck](TableCheck.lean), [additional equality and degree checks](../Degree21Check.lean) |

The [verification guide](../README.md) lists the exact replay and source-build commands. Running `lake build` alone prepares the underlying library. Run `python3 verification/research.py --build` from the repository root for the whole v2 development.

## Original library

| Section | Lean file | Content |
|---|---|---|
| 1 | [Defs](MoufangAssoc/Defs.lean) | Loop identities, permutation invariance, counting and quotient monotonicity |
| 1–2 | [Quotients](MoufangAssoc/Quotients.lean) | Normality of the nucleus, smallest nonassociative quotient and its monolith |
| 2 | [Nuclear](MoufangAssoc/Nuclear.lean) | Nuclear extensions, including the direct characteristic-two argument |
| 3.1–3.3 | [AffineTransport](MoufangAssoc/AffineTransport.lean) | Splitting, transport identities and the half-coset bound |
| 3.4 | [Affine](MoufangAssoc/Affine.lean) | Three tests, the 11/32 bound and strictness in the stated affine setting |
| 4 | [Triality](MoufangAssoc/Triality.lean) | Triality data, factor orbits and the affine reduction |
| v1 only | [Paige](MoufangAssoc/Paige.lean) | Split octonions and the two Paige models |
| 5 | [TrialityChein](MoufangAssoc/TrialityChein.lean) | Reduction from a nonabelian group monolith to a Chein loop |
| 5, 9 | [CheinAndEquality](MoufangAssoc/CheinAndEquality.lean) | Counting, quotient structure, determinant and sharpness |
| v1 theorem | [Main](MoufangAssoc/Main.lean) | The three hypotheses, case reduction and final implications |

The original files remain as checked in v1. In a comment in [CheinAndEquality.lean](MoufangAssoc/CheinAndEquality.lean#L1618-L1629) the determinant indicator is reversed. The theorem and proof use the correct convention. A zero determinant means association. The original conditional statements in [Audit.lean](../Audit.lean) are retained for comparison.
