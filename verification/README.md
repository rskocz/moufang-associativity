# The associativity probability of a finite Moufang loop

**Verification for preprint v2 · All finite orders · 24 December 2026**

[Read the four-page proof guide](../paper/Moufang-Route-B.pdf) · [Inspect the literal theorem](moufang_assoc/TableCheck.lean) · [Read the single-theorem replay](research-evidence/single.txt)

## Result

Let $Q$ be a finite nonassociative Moufang loop. Write $A$ for the number of ordered triples $(x,y,z)$ satisfying $(xy)z=x(yz)$, with repetitions allowed. Write $N(Q)$ for the nucleus, consisting of elements that associate with every pair in all three positions. The theorem proved here is

$$
\frac{A}{|Q|^3}\leq\frac{43}{64},
\qquad
\frac{A}{|Q|^3}=\frac{43}{64}\quad\Longleftrightarrow\quad Q/N(Q)\cong C_2^3.
$$

The bound is attained. The original [order-16 example](moufang_assoc/MoufangAssoc/Main.lean) supplies `ahmadidelir_sharpness`. The additional [degree and equality checks](Degree21Check.lean) derive the determinant test at equality. In binary cube coordinates, a triple associates precisely when its three images have determinant zero.

This release follows [v1.0.0](https://github.com/rskocz/moufang-associativity/releases/tag/v1.0.0). The new route proves the result without an input from the classification of finite simple Moufang loops. The earlier conditional theorems retain their explicit hypotheses. They are useful for comparing the two approaches. The result here has received machine checks. Human peer review is separate.

## Which statement to read

1. [`moufang_associativity`](moufang_assoc/TableCheck.lean) begins with a finite type, a binary operation and a unit. It assumes the two unit laws, bijective left and right translations, the identity $(xy)(zx)=(x(yz))x$, and a witness to nonassociativity. The count is a literal filter on ordered triples. The equality condition asks for a surjective homomorphism onto $(\mathbb Z/2)^3$ whose kernel is exactly the nucleus. There is no hypothesis about the order, the graph degree or a classification.
2. [`ahmadidelir_unconditional`](moufang_assoc/RouteBComplete.lean) uses the project’s Moufang loop interface and the actual quotient by the nucleus. [`QuotientIsCube` and `fromSingleLaw`](Audit.lean) specify the isomorphism and construct the interface from the single identity.
3. [`Obstruction.no_degree`](moufang_assoc/BlockContradiction.lean) proves the contradiction for an arbitrary common degree $r$. The next lemmas derive the regularity and density hypotheses, exclude every obstruction and apply the original reduction. [`profile_eliminated`](Degree21Check.lean) also supplies the exact argument left open in the previous `finish_profile` theorem.

## Why degree 21 disappears

Suppose the result failed. The [reduction](moufang_assoc/Reduction.lean) and [exceptional pair lemma](moufang_assoc/Frontier.lean) would give a quotient $R$ with no nontrivial associative normal subloop and a pair $x,y$ such that

$$
S=\{t\in R:(xy)t=x(yt)\}\ne R,\qquad 3|S|>2|R|.
$$

Put $m=|R|$ and $D=R\setminus S$. The [failure graph](moufang_assoc/ClassGraph.lean) has $q$ row classes of the same size $k$ and degree $r$, so $m=kq$ and $|D|=kr$. Thus $3r<q$. The [binary quotient](moufang_assoc/BinaryBlocks.lean) partitions the elements of $R$ into blocks.

* **A quarter of the elements lie in blocks entirely contained in $D$.** Fix a successful shift $s$ for which some pair of distinguishable rows becomes equal after right multiplication by $s$. Let $U$ consist of all the columns distinguishing any such pair. The [propagation lemmas](moufang_assoc/FullBlock.lean) make membership in $U$ constant on blocks. For a fixed $z\in U$, [right translation by $z$](moufang_assoc/ChangeHalf.lean) injects $R\setminus U$ into $U$. If $B$ denotes the union of the blocks contained in $D$, the [two translates lemma](moufang_assoc/FullQuarter.lean) gives $U\subseteq B\cup L_s^{-1}(B)$. Hence $m\le 2|U|\le4|B|$.
* **At least an eighth of each block lies in $D$.** Compare the reflections $j_a(t)=(at^{-1})a$ for two centres with the same label. A [relative offset](moufang_assoc/FibreDistance.lean) lets the test block move with the centres. Agreement on more than three quarters of a block leaves a point passing [four simultaneous tests](moufang_assoc/FibreQuarter.lean). This forces associativity in a normal subloop, so the [centres coincide](moufang_assoc/FibreSeparation.lean). Now choose a centre moved by the inner permutation $F=L_{xy}^{-1}L_xL_y$. The reflections at $a$ and $F(a)$ disagree on at least a quarter of every block. Since $F$ fixes exactly $S$, each disagreement requires a failure at $t$ or its reflection. [Each failure accounts for at most two disagreements.](moufang_assoc/FibreEighth.lean)

Use the eighth estimate only off $B$ to avoid double counting. Then

$$
8|D|\ge8|B|+(m-|B|)=m+7|B|\ge11m/4.
$$

Consequently $32r\ge11q$, contradicting $3r<q$. At $q=64$ the first inequality requires $r\ge22$ and the second requires $r\le21$. The [regression checks](Degree21Check.lean) confirm both that the old arithmetic allowed $(64,21)$ and that the strengthened estimates exclude it. No enumeration of degrees is needed.

## What was checked

| Check | Result |
| --- | --- |
| [Isolated source rebuild](research-evidence/source.txt) | The local project was compiled in an empty project build directory with cached external dependencies. The fresh export passed Lean kernel replay. |
| [Source audit](research-evidence/audit.txt) | 120 modules, 3,473 declarations and 2,789 theorem entries. The audit includes private and generated declarations. |
| [Final theorem alone](research-evidence/single.txt) | Lean kernel and Nanoda accepted the export rooted only at `moufang_associativity`. Nanoda checked 16,462 declarations. |
| [Research export](research-evidence/replay.txt) | [280 named theorems](research-targets.txt) and their dependencies. Lean kernel and Nanoda accepted the export. Nanoda checked 27,541 declarations. |
| [Degree 21 and compatibility checks](research-evidence/degree21.txt) | Separate source check of the former boundary, all-degree arithmetic, original reduction, determinant criterion and sharpness statement. |
| [Re-export comparison](research-evidence/compare.txt) | Both exports from the isolated rebuild match the archived uncompressed proofs byte for byte. |

The final statement, its degree-independent contradiction and the complete project audit use only `propext`, `Classical.choice` and `Quot.sound`. A theorem's explicit assumptions matter independently of its axiom list. The single-theorem replay shows the fully expanded conclusion and verifies the presence of the new lemmas. Its exported names contain none of `GZPublishedInputs`, `PaigeClassification`, `ProfileOrder`, `table_profile` or `finish_profile`. The optional compatibility file imports the main result and is outside both proof exports.

The source log retains the original library's deprecation and style warnings for transparency. The nine new modules from `FibreDistance` to `TableCheck` compile without warnings. The source audit counts project declarations. Export counts also include dependencies used from Lean and Mathlib, and the exports overlap.

## Reproduction

Use Python 3 and the [pinned Lean toolchain](moufang_assoc/lean-toolchain) with `leanchecker-paranoid` on the path. Nanoda is optional and uses `nanoda_bin`. The archived exports can be replayed without downloading Mathlib. Run from the repository root.

```sh
python3 verification/single.py
python3 verification/single.py --nanoda
python3 verification/research.py --nanoda
```

- The first command checks [the focused export](Single.ndjson.xz) with the Lean kernel. The next also runs Nanoda. The third checks the [larger export](Research.ndjson.xz).
- Use `--inspect` by itself with either script to check hashes, theorem names and the axiom list using Python alone. This option skips proof checking. The two exports expand to about 114 MB and 221 MB respectively.
- Nanoda uses a strict axiom list in [the single-theorem configuration](single-nanoda.json) and [the research configuration](research-nanoda.json). Its printed theorem uses an underscore for the suppressed proof body.

For a source build, install Git and Lake with the pinned Lean version. Allow network access for the locked dependencies and several GB of storage. The [Lake manifest](moufang_assoc/lake-manifest.json) fixes the Mathlib revision. The following commands compile the original library, the [research modules](research-modules.txt) and the [source audit](moufang_assoc/ResearchAudit.lean), then check the fresh terms and compare both exports.

```sh
python3 verification/research.py --build
cd verification/moufang_assoc
lake env python3 ../compare.py
```

For an existing Lake environment with the original library built, run `lake env python3 ../research.py --local` from `verification/moufang_assoc`. You can run just the extra boundary checks there with `lake env lean -R .. ../Degree21Check.lean`. A byte comparison is stricter than proof replay and may be sensitive to toolchain or environment differences.

The [SHA-256 manifest](../SHA256SUMS) covers all tracked files except itself. Sources for the [proof guide](../paper/proof_guide.py) use ReportLab, pypdf and the listed Windows fonts, independently of the Lean build.

## Scope of the archived v1 files

The [v1 release](https://github.com/rskocz/moufang-associativity/releases/tag/v1.0.0) preserves the original notes, source and PDF. In this checkout `prooftargets.ndjson.xz`, `targets.txt`, `evidence/` and the related checker files document that earlier conditional proof. Run `bash verification/recheck-v1.sh lean` to inspect and replay it. The normal [recheck script](recheck.sh) now tests the unconditional theorem. The [module guide](moufang_assoc/README.md) identifies both versions.

For an independent computation of the two examples, run `python3 verification/checktables.py`. It gives 2,752 associating triples out of 4,096 for the Chein loop of order 16 and 179,712 out of 1,728,000 for the Paige loop of order 120. These computations are illustrations and supply no premises to the theorem.
