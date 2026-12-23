# MoufangAssoc

This is the Lean project for [The associativity probability of a finite Moufang loop](../../paper/Moufang-Preprint-v1.pdf).
The upper bound and necessity of the equality condition use the hypothesis
[`GZPublishedInputs`](MoufangAssoc/Main.lean#L444-L474). The converse and the
order-16 example do not require that hypothesis. See the
[verification notes](../README.md) for the mathematical justification of all three fields.

## Sources by paper section

| Section | Lean file | Content |
|---|---|---|
| 1 | [Defs](MoufangAssoc/Defs.lean) | Loop identities, permutation invariance, counting and quotient monotonicity |
| 1–2 | [Quotients](MoufangAssoc/Quotients.lean) | Normality of the nucleus, smallest nonassociative quotient and its monolith |
| 2 | [Nuclear](MoufangAssoc/Nuclear.lean) | Nuclear extensions, including the direct characteristic-two argument |
| 3.1–3.3 | [AffineTransport](MoufangAssoc/AffineTransport.lean) | Splitting, transport identities and the half-coset bound |
| 3.4 | [Affine](MoufangAssoc/Affine.lean) | Three tests, the 11/32 bound and strictness in the stated affine setting |
| 4 | [Triality](MoufangAssoc/Triality.lean) | Triality data, factor orbits and the affine reduction |
| 5.1 | [Paige](MoufangAssoc/Paige.lean) | Split octonions and the two Paige models |
| 5.2 | [TrialityChein](MoufangAssoc/TrialityChein.lean) | Reduction from a nonabelian group monolith to a Chein loop |
| 5–6 | [CheinAndEquality](MoufangAssoc/CheinAndEquality.lean) | Counting, quotient structure, determinant and sharpness |
| Theorem 1 | [Main](MoufangAssoc/Main.lean) | The three hypotheses, case reduction and final implications |

Build from this directory with `lake build` using the supplied toolchain and lockfile.
Use `lake env leanchecker -v MoufangAssoc` to replay the project. The separate
[Audit.lean](../Audit.lean) derives table-level statements and checks the canonical quotient.
The [full rebuild script](../rebuild.sh) includes those checks.

The archived Lean files are unchanged. In one comment near line 1618 of
[CheinAndEquality.lean](MoufangAssoc/CheinAndEquality.lean#L1618-L1629) the determinant
indicator is reversed. The statement and proof use the correct convention.
A zero determinant means association.
