# Tight communication bounds for prediction in binary freezing cellular automata

[![Lean proof audit](https://github.com/ghost-anpo/binary-freezing-ca/actions/workflows/lean.yml/badge.svg)](https://github.com/ghost-anpo/binary-freezing-ca/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25535782.svg)](https://doi.org/10.5281/zenodo.25535782)

How much information must two players exchange to predict one cell if each cell can change only once?

For each fixed dimension $d \ge 1$, this Lean 4 project gives a two-state, nearest-neighbor rule for which exact deterministic prediction at time $n$ requires

$$
\Theta_d\!\left(n^{d-1}\log_2(n+1)\right)
$$

bits in the worst case. The lower bound encodes a comparison of two arrays in the arrival times of signals. The upper bound records changes on the two layers adjacent to the cut.

[Main theorem](Binary/Tight.lean#L97) · [Encoding](Binary/Encoding.lean) · [Proof audit](Audit.lean) · [Review guide](REVIEW.md)

## Reproduce the proof

Install Git and [elan](https://github.com/leanprover/elan) first. Use the included `lean-toolchain` and `lake-manifest.json` unchanged. They select Lean **4.30.0** and Mathlib **v4.30.0** (commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`).

```sh
git clone https://github.com/ghost-anpo/binary-freezing-ca.git
cd binary-freezing-ca
lean --version
lake exe cache get
lake build
lake test
```

The first setup normally needs network access for the toolchain and dependencies. The cache command downloads compiled Mathlib dependencies and can be skipped if they are already available or if you want to build them from source. For a smaller download, replace the cache command with the one in the [CI workflow](.github/workflows/lean.yml), which requests only the Mathlib imports and their dependencies.

`lake build` builds [Binary.lean](Binary.lean), which imports the symmetry and communication results. `lake test` compiles [Audit.lean](Audit.lean). It type-checks the stated finite inequalities and the reduction from word inequality, and checks the transitive axioms of ten named declarations. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A dependency on `sorryAx` or any other axiom fails the audit. To print the audit again without relying on Lake's replayed output, run `lake env lean -DwarningAsError=true Audit.lean` after the build.

## The prediction problem

Fix a dimension $d=k+1$ with $k$ a natural number. Every integer lattice site holds a bit. All sites update simultaneously. A one persists. A zero turns into a one exactly when the two neighbors along at least one coordinate axis disagree.

$$
F(c)(z) = c(z) \lor \bigvee_{i=1}^{d} \bigl(c(z-e_i) \oplus c(z+e_i)\bigr).
$$

The public horizon is $n$. Alice receives the initial bits in the part of $[-n,n]^d$ with first coordinate $x\le 0$. Bob receives the rest. They must output the bit at the origin after $n$ steps, exactly, for **all** inputs. The output is public. Local computation is free and communication may be interactive. Write $C(k,n)$ for the least worst-case bit budget of a deterministic protocol.

## What Lean proves

[BinaryCA.tight](Binary/Tight.lean) proves the following integer inequalities. Write $H=2k+1$ and $L=\lfloor\log_2 n\rfloor$. For every $k$ and $n$ with $n\ge(2H)^2$,

$$
n^k L \le 4(2H)^k C(k,n), \qquad
C(k,n) \le 16(k+2)3^k n^k L.
$$

For fixed $d$, both constants are independent of $n$, and $L$ grows as $\log_2(n+1)$. Hence the communication complexity is $\Theta_d(n^{d-1}\log_2(n+1))$. This last asymptotic interpretation is a mathematical consequence of the inequalities. The Lean target states the inequalities directly. [BinaryCA.symmetry](Binary/Symmetry.lean) separately proves equivariance under coordinate permutations and independent sign changes.

The bound concerns deterministic exact communication with arbitrary input halves. It gives no runtime bound for simulating a prescribed input, no bounded-error lower bound, and no classification of other rules.

## Proof guide

| Source | What to inspect |
| --- | --- |
| [Grid](Binary/Grid.lean) | `step`, `persists`, `local_run`, `input`, `predict` define the dynamics, finite window and observed bit. |
| [Symmetry](Binary/Symmetry.lean) | `uniform` and `symmetry` include permutations that move the cut axis. |
| [Arrival](Binary/Arrival.lean) | `front` tracks a half-line. `Sources.back`, `Sources.descend` and `Sources.arrival` prove the first-arrival criterion under explicit hypotheses. |
| [Encoding](Binary/Encoding.lean) | `source_laws` discharges those hypotheses. `reduction` identifies the output with **inequality** of the two words. |
| [Protocol](Binary/Protocol.lean) | `Tree.rectangles` and `lower` count distinguishable transcripts in arbitrary protocol trees. |
| [Boundary](Binary/Boundary.lean) | `Good` and `correct_until` relate a public log and private simulations to the true trajectory. |
| [Exchange](Binary/Exchange.lean) | `progress`, `finished` and `exchange_ok` justify the protocol including ties and early termination. |
| [Tight](Binary/Tight.lean) | `upper` gives a protocol, `CC` takes the least sufficient budget and `tight` bounds it. |

### How the lower bound works

Choose $q\ge2$ with $(2k+1)q\le n$. Each word has $q^k$ entries. Entry $u$ lies on the line with transverse coordinates $2u$. The two players independently place a one at distances $a_u$ and $b_u$ from the comparison plane on opposite sides. Lean stores a distance from 1 through $q$ as a value of `Fin q` plus one. Other lines are filled off the plane. The plane itself starts at zero.

A mismatch on that line gives an arrival candidate $\min(a_u,b_u)+\sum_i 2u_i$. Signed height prevents cancellation along a fastest path. If no entry differs, the origin stays zero. Thus at the deadline the output is one exactly when the two words differ. The $q^{q^k}$ equal pairs must produce distinct transcript codes, giving $q^{q^k}\le 2^C$.

For example, in two dimensions take $q=3$ and compare distances $(2,1,3)$ and $(2,3,3)$ on rows $0,2,4$. The only mismatch is on row 2. Its signal reaches the comparison line at time 1 and the origin at time 3. Changing the second word to $(2,1,3)$ keeps the origin at zero.

### How the upper bound works

Only the layers $x=0$ and $x=1$ exchange information across the cut. Each player privately simulates with the events already agreed upon. They report proposed next events, accept one earliest event and repeat. Each relevant site turns on at most once. The protocol proof bounds the total cost even when several sites activate simultaneously.

## Related work

- [Dürr, Rapaport and Theyssier (2004)](https://arxiv.org/pdf/cs/0210008#page=8) compare run lengths for elementary rule 132. In one dimension the rule here is 222, obtained by exchanging the two states.
- [Goles, Ollinger and Theyssier (2015), Theorem 3](https://www.univ-orleans.fr/lifo/membres/Nicolas.Ollinger/papers/ifca.pdf#page=7) give the general communication upper bound for freezing cellular automata.
- [Ollinger and Theyssier (2022), Theorem 3](https://doi.org/10.46298/dmtcs.5734) give the upper bound for bounded-change automata. The construction here attains that order for a binary freezing rule.

## Authorship and verification

**Tianze Cai** (Anpo, [@ghost-anpo](https://github.com/ghost-anpo)) · [ORCID 0009-0001-6966-8100](https://orcid.org/0009-0001-6966-8100)

To cite this Lean 4 formalization, use [CITATION.cff](CITATION.cff) and include the commit or release you verified. The [Zenodo archive](https://doi.org/10.5281/zenodo.25535782) preserves commit [`ec7ca9235bf89`](https://github.com/ghost-anpo/binary-freezing-ca/tree/ec7ca9235bf89186eb830b6a646887d71a271279).

OpenAI Codex assisted with the construction, proof development, Lean implementation and documentation. See the [review guide](REVIEW.md) for the correspondence between the formal model and the communication problem. This repository makes no claim of priority or external peer review.

[Copyright © 2026 Anpo. All rights reserved.](LICENSE)
