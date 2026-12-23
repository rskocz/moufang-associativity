# The associativity probability of a finite Moufang loop

**Robert Skoczylas** · Independent Researcher · [rskoczylas10@gmail.com](mailto:rskoczylas10@gmail.com)

Preprint **v2** · 24 December 2026 · Awaiting peer review

[Preprint (PDF)](paper/Moufang-Preprint-v2.pdf) · [LaTeX source](paper/main.tex) · [Four-page proof guide](paper/Moufang-Route-B.pdf) · [Lean theorem](verification/moufang_assoc/TableCheck.lean) · [Verification](verification/README.md) · [Release notes](RELEASE.md)

## The result

Choose three elements of a finite nonassociative Moufang loop $Q$ independently and uniformly, allowing repetitions. The probability that they associate satisfies Ahmadidelir's conjectured bound

$$
P(Q)=\Pr((xy)z=x(yz))\leq\frac{43}{64},
\qquad
P(Q)=\frac{43}{64}\iff Q/N(Q)\cong C_2^3.
$$

Here $N(Q)$ is the nucleus. At equality a triple fails to associate exactly when its images form a basis of the three-dimensional binary vector space. There are $7\cdot6\cdot4=168$ ordered bases among $8^3=512$ triples. The other $344$ give $344/512=43/64$. The Chein loop $M(D_8,2)$ attains this bound at order 16.

## What changed in v2

**The Lean proof covers every finite order with no classification hypothesis.** The [v1 release](https://github.com/rskocz/moufang-associativity/releases/tag/v1.0.0) derived the upper bound and necessity of the equality criterion from three explicit mathematical inputs. The new proof constructs the enveloping triality model, establishes the needed facts about orbits of simple factors and bypasses the remaining Paige classification.

Sections 6–8 of the paper explain the graph argument. In a hypothetical counterexample a pair must associate with more than two thirds of the possible third entries. Partition the entries into blocks. At least a quarter of the entries belong to blocks consisting entirely of failures. In each remaining block, at least one eighth of the entries fail. This forces a failure proportion of at least

$$
\frac14+\frac34\cdot\frac18=\frac{11}{32}>\frac13.
$$

The contradiction works in every graph degree. The appendix records the relation between the paper and the formal proof, including the different treatment of small orders.

## Check the proof

- [`moufang_associativity`](verification/moufang_assoc/TableCheck.lean) states the integer count directly for a finite multiplication table with an identity, bijective translations, one Moufang law and a witness to nonassociativity. It spells out the entire equality criterion.
- [`ahmadidelir_unconditional`](verification/moufang_assoc/RouteBComplete.lean) uses the actual quotient by the nucleus. [`Obstruction.no_degree`](verification/moufang_assoc/BlockContradiction.lean) is the uniform contradiction.
- [The single-theorem record](verification/research-evidence/single.txt) shows the statement and all three axioms, `propext`, `Classical.choice` and `Quot.sound`. Both the Lean kernel and Nanoda accepted the proof. Nanoda checked 16,462 declarations in this export.
- [The source audit](verification/research-evidence/audit.txt) covers 120 project modules. [The re-export comparison](verification/research-evidence/compare.txt) records byte-for-byte agreement after a fresh project build.

From the repository root, Python 3 alone suffices for the finite examples and hash inspection. The third command checks the proof with the pinned Lean 4.37.0-rc1 toolchain and requires no Mathlib checkout.

```sh
python3 verification/checktables.py
python3 verification/single.py --inspect
python3 verification/single.py
```

For a full rebuild, independent checking with Nanoda and the earlier conditional results, see the [verification guide](verification/README.md). The [manual GitHub workflow](.github/workflows/check.yml) checks the manifest, finite examples and the v2 proof. To typeset the manuscript, run `pdflatex -jobname=Moufang-Preprint-v2 main.tex` three times in `paper/`.

## Authorship and review

Robert Skoczylas initiated and coordinated the investigation. OpenAI's ChatGPT (Astra) suggested the problem and developed the original proof strategy. A second AI system (Neon) produced the main v1 Lean formalisation. ChatGPT and Codex developed the later arguments, wrote the additional Lean proofs, ran checks and prepared the revised manuscript. The appendix describes the contributions. The machine checks concern the formal statements and proofs. Human review of the mathematics and exposition remains welcome.

Please cite [the preprint](CITATION.cff) with its version. For corrections, please include the section or Lean declaration in a repository issue or email. Third-party notices for the exported dependencies are in [verification/licenses](verification/licenses/).
