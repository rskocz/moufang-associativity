# The associativity probability of a finite Moufang loop · v1.0.0

**Robert Skoczylas · Preprint v1 · 23 December 2026**

This first version presents a proposed proof of the $43/64$ bound for all finite nonassociative Moufang loops. It also characterises equality by the quotient $Q/N(Q)\cong C_2^3$ and gives an example of order 16.

The Lean formalisation proves the upper bound and necessity of the equality criterion from three explicit inputs derived in the paper from Grishkov and Zavarnitsine. The converse and the example are independent of those inputs. The PDF appendix describes the roles of the human investigator and the AI systems in developing the proof, manuscript and Lean code. The paper has not been peer reviewed.

## Contents

- `paper/` contains the preprint and its single-file LaTeX source.
- `verification/` contains the Lean project, the audit, the compressed proof export, checkers' logs and reproduction instructions.
- `SHA256SUMS` records the file hashes for this version. Run `sha256sum -c SHA256SUMS` from the extracted repository root on Linux.
- `CITATION.cff` contains the preferred preprint citation.

The original build and independent Nanoda check were recorded on 22 December 2026. The release check on 23 December 2026 verified the checksums, both finite examples and Lean kernel acceptance of the restored export. The documentation describes the hypotheses explicitly and preserves the checked Lean sources and pinned dependencies.

For comments on the proof, the most useful starting points are the conditional count in §3.4 and the three applications of the literature in §§4–5.
