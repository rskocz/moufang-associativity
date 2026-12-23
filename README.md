# The associativity probability of a finite Moufang loop

**Robert Skoczylas** · Independent Researcher · [rskoczylas10@gmail.com](mailto:rskoczylas10@gmail.com)  
Preprint v1 · 23 December 2026 · Not peer reviewed

[Read the paper](paper/Moufang-Preprint-v1.pdf) · [LaTeX source](paper/main.tex) · [Lean sources](verification/moufang_assoc) · [Verification notes](verification/README.md) · [Release notes](RELEASE.md)

How often can a finite nonassociative Moufang loop behave associatively? Choose three elements independently and uniformly, with repetitions allowed. This preprint proposes a proof of Ahmadidelir's bound and characterises equality.

$$
P(Q)=\Pr((xy)z=x(yz))\leq \frac{43}{64},
\qquad
P(Q)=\frac{43}{64}\iff Q/N(Q)\cong C_2^3.
$$

Here $N(Q)$ is the nucleus. At equality, the two bracketings disagree exactly when the three images form a basis of the binary vector space of dimension three. There are $7\cdot6\cdot4=168$ ordered bases among $8^3=512$ triples. The remaining $344$ triples give $344/512=43/64$.

## Where to start

- **For the argument**, see §1 for the reduction, §3 for the three simultaneous tests on affine extensions and §6 for equality. The counting argument extends the setting of [Levin's theorem](https://arxiv.org/abs/2501.02294), which assumes nuclear commutators.
- **For the formal statement**, see [Audit.table_result](verification/Audit.lean#L106) for the integer inequality on multiplication tables and [Audit.canonical_result](verification/Audit.lean#L91) for the actual quotient by the nucleus.
- **For the remaining mathematical checks**, compare the [three hypotheses in Main.lean](verification/moufang_assoc/MoufangAssoc/Main.lean#L444-L474) with [Grishkov and Zavarnitsine](https://arxiv.org/abs/0709.2696), §§3 and 5. The paper and [verification notes](verification/README.md) give the intervening arguments.

## Scope of formal verification

| Claim | Status in Lean |
|---|---|
| Upper bound for all finite nonassociative Moufang loops | Proved given `GZPublishedInputs` |
| Equality implies the stated quotient | Proved given the same three inputs |
| The quotient forces equality and the determinant test | Proved without those inputs |
| An extremal loop exists at order 16 | Proved without those inputs |

The three inputs concern the reduced enveloping group, orbits of nonabelian simple factors and the case of a nonassociative monolith. Their justification uses the literature outside Lean. The kernel checks the resulting implications. It does not construct the missing argument of type `GZPublishedInputs`.

## Reproduce the checks

From the repository root, the two finite examples require only Python 3.

```bash
python3 verification/checktables.py
```

| Loop | Order | Nucleus size | Associating triples | Probability |
|---|---:|---:|---:|---:|
| Chein $M(D_8,2)$ | 16 | 2 | 2,752 / 4,096 | 43/64 |
| Paige $M(2)$ | 120 | 1 | 179,712 / 1,728,000 | 13/125 |

With Lean 4.37.0-rc1 installed on Linux, run the following to unpack and replay the supplied proof. This route does not require a Mathlib checkout.

```bash
bash verification/recheck.sh lean
```

For a source build, the separate Nanoda check, prerequisites and recorded results, see [verification/README.md](verification/README.md). The [manual GitHub workflow](.github/workflows/check.yml) runs the archived kernel check when a maintainer selects **Actions → Check archived Lean proof → Run workflow**. It does not rebuild Mathlib.

To typeset the paper, run `pdflatex main.tex` twice in [paper](paper/), or use `latexmk -pdf main.tex`. All references are in the source file.

## Use of AI

Robert Skoczylas initiated this investigation and coordinated the formalisation and checks. OpenAI's ChatGPT (Astra) developed the proof strategy, including the three simultaneous tests in §3, and generated substantial parts of the argument and manuscript. A second AI system (Neon) produced the main Lean formalisation. ChatGPT also prepared the additional audit statements, ran verification tools and revised the exposition. The available records do not establish exact model versions.

## Citation and feedback

Robert Skoczylas. *The associativity probability of a finite Moufang loop*. Preprint v1, 23 December 2026. See [CITATION.cff](CITATION.cff).

Corrections are welcome by email or through a repository issue. Please identify the section or Lean declaration and the version examined. Third-party licence notices for the proof export are in [verification/licenses](verification/licenses/).
