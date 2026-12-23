# Reproducing the Moufang associativity proof

For a finite nonassociative Moufang loop $Q$, let $A(Q)$ count the ordered triples, including repetitions, for which $(xy)z=x(yz)$. The [preprint](../paper/Moufang-Preprint-v1.pdf) gives the bound and equality criterion

$$
64A(Q)\le 43|Q|^3,\qquad
64A(Q)=43|Q|^3\iff Q/N(Q)\cong C_2^3.
$$

**Scope of verification.** The Lean proofs of the bound and the forward implication take [GZPublishedInputs](moufang_assoc/MoufangAssoc/Main.lean#L444-L474) as an explicit argument. The three fields follow from published results by the mathematical arguments below. The project does not construct that argument in Lean. The converse and the order-16 example are independent of it. No nuclear-commutator hypothesis is imposed on $Q$.

Start with [Audit.lean](Audit.lean) to compare the formal statement with the paper. The declaration `table_result` starts with a finite multiplication table, a two-sided identity, bijective translations, the law $(xy)(zx)=(x(yz))x$ and nonassociativity. It describes equality by a surjective homomorphism to the binary cube with kernel exactly the nucleus. The declarations `canonical_result` and `canonical_converse` use the project's actual quotient by the nucleus. The [module guide](moufang_assoc/README.md) connects the source files to the paper.

## Check the saved proof

Run commands from the **repository root** on Linux with Bash, Python 3 including `lzma`, and `sha256sum`. Allow about 175 MiB of free space for the decompressed export. It includes dependencies, so replay needs no Mathlib checkout. Choose one mode.

```bash
bash verification/recheck.sh lean
bash verification/recheck.sh inspect
bash verification/recheck.sh nanoda
bash verification/recheck.sh both
```

Every mode checks the manifests, restores the export if absent, checks its digest, looks for all [17 target declarations](targets.txt), checks the exported axiom names and runs both finite examples.

- **lean** is the default. Put `lean` and `leanchecker-paranoid` from Lean 4.37.0-rc1 on your path. The script selects the pinned toolchain through Elan, verifies the Lean version and replays the export from an empty environment.
- **inspect** stops after the shared checks. It does no proof checking.
- **nanoda** runs [Nanoda](https://github.com/ammkrn/nanoda_lib) using `nanoda_bin` and [the axiom allowlist](nanoda.json). The recorded run used version 0.4.31.
- **both** runs the Lean kernel and Nanoda in succession.

## Rebuild from source

Use Git, Lake and the [pinned Lean toolchain](moufang_assoc/lean-toolchain). The [rebuild script](rebuild.sh) fetches dependency cache entries, builds the project, replays the modules, compiles the audit and checks a fresh export in `verification/rebuilt.ndjson`. Choose the second command to include Nanoda.

```bash
bash verification/rebuild.sh
RUN_NANODA=1 bash verification/rebuild.sh
```

Keep the [lockfile](moufang_assoc/lake-manifest.json). It pins Mathlib to `d989bc75d25164ab5841498eed836df2dbdaf8ce` although the dependency declaration names the moving master branch. Its historical root name, `EPiPrimes`, affects automatic checker discovery. The script supplies `MoufangAssoc` explicitly. An optional first argument accepts an absolute path to a Lake package override file for pinned local checkouts. The cache step can still require network access.

## Why the three premises apply

The following arguments use A. N. Grishkov and A. V. Zavarnitsine, [*Sylow's theorem for Moufang loops*](https://arxiv.org/pdf/0709.2696), §§3 and 5. They explain the passage from the published results to the Lean hypotheses.

### 1. Reduced enveloping group

Take Doro's universal group $G$ with triality $S=\langle\sigma,\rho\rangle$ and put $K=Z_S(G)$. The paragraph after Lemma 3 identifies the triality loop of $G/K$ with the original loop. Equations (2)–(3) and Lemma 2 give the multiplication, generation and commutation properties in [TrialityData](moufang_assoc/MoufangAssoc/Triality.lean#L43-L59).

For reducedness, let $U$ be the preimage of a normal subgroup fixed pointwise by $S$ in $G/K$. For $u\in U$, the element $m=u^{-1}\sigma(u)$ lies in $K$. Hence $\sigma(m)=m=m^{-1}$ and triality gives $m^3=1$ since $\rho(m)=m$. Thus $m=1$. Now $\sigma$ fixes $U$ pointwise, and $(\sigma\rho)^2=\rho^3=1$ forces $\rho$ to do likewise. Consequently $U\le K$.

### 2. Orbits of simple factors

For an $S$-invariant product $V\cong F^n$, the hypothesis requires $F$ to be **nonabelian simple**. The coordinate actions transport supports by the specified permutations. Each orbit $O$ therefore defines a stable subproduct $V_O$. A nontrivial normal subgroup of $V_O$ contains a full factor. Take a commutator with an element supported where a chosen member has nonidentity coordinate. Triviality of the centre allows a nontrivial commutator there, and simplicity gives the factor. Transitivity then gives all factors if the subgroup is $S$-invariant.

Thus $V_O$ is finite and $S$-simple. Lemma 4(i), (iv) and (v) give a fixed singleton, a permuted triple after identifying the coordinates, or a singleton yielding a simple nonassociative Paige loop. In the triple case the equivariant isomorphism restricts to the required coordinate identifications. In the last case $\rho(m)^{-1}\sigma(\rho(m))=m$ identifies the supported loop with the intersection of $V_O$ and the ambient triality loop.

### 3. Nonassociative monolith

Pass to a smallest nonassociative quotient $R$ of $Q$. Its monolith $A$ is the unique minimal nontrivial normal subloop. If nonassociative, it is simple by Theorem 3(i). A nontrivial group-type radical would contain $A$ as a normal subloop and hence have a nongroup composition factor. This contradicts the definition of group type.

Theorem 3(ii) now places $R$ between one Paige factor and its diagonal extension. These coincide for even $q$. For odd $q$ the simple loop has index two in the extension. The [Zorn models](moufang_assoc/MoufangAssoc/Paige.lean) use the projective image of norm-one elements for the simple loop and all invertible lines for the extension.

## Recorded checks and limitations

**23 December 2026.** The [release check](evidence/release-check.log) restored the export and recorded acceptance by Lean 4.37.0-rc1. Within the Lean project only the README changed, with [input checksums](input-checksums) refreshed. The Lean sources, configuration and uncompressed proof are unchanged.

**22 December 2026.** The [build](evidence/build.log) completed 6,669 jobs with warnings. A Git certificate-chain failure led to using nine pinned source snapshots with Lake overrides. [Module replay](evidence/replay.log) covered 11 modules. The [audit](evidence/audit.log) scanned 1,542 declarations and found only `propext`, `Classical.choice` and `Quot.sound`. An explicit premise remains visible in the theorem type even when absent from the axiom list. [Nanoda](evidence/nanoda.log) checked 23,940 declarations including dependencies without errors. [Lean4Lean](evidence/lean4lean.log) rejected the binary header before checking proofs.

The [finite checks](checktables.py) counted 2,752 associating triples out of 4,096 for $M(D_8,2)$ and 179,712 out of 1,728,000 for $M(2)$. In the first example, association means **zero determinant**. A [source comment](moufang_assoc/MoufangAssoc/CheinAndEquality.lean#L1618-L1625) reverses the indicator. The theorem and exhaustive test agree.

The revised module guide also clarifies the scope of [the affine strictness result](moufang_assoc/MoufangAssoc/Affine.lean#L1393). Its formal hypotheses include an affine extension with a nonnuclear element in the identity fibre.
