# Common-multiplier exclusions for Legendre pairs of length 333

In simple terms: A Legendre pair is a pair of ±1 sequences whose correlations cancel 
in a precise way; they're building blocks for Hadamard matrices, one of the oldest 
open constructions in combinatorial design theory. For length 333, prior work left 
nine symmetry classes ("multiplier classes") unresolved. This repository closes four 
of them — two by a new modular obstruction, two by applying an existing certificate — shrinking 
the open ledger to five. The paper is self-contained, and every computational claim 
ships with an independent verifier you can run in seconds without any solver or network access.

## Results at a glance

| IDs | before | after | mechanism |
| --- | --- | --- | --- |
| 9, 10 | open | excluded | mod-8 obstruction on the 9-compression (new; §3–4) |
| 2, 7 | open | excluded | shift-111 certificate (upstream's, applied; §6) |
| 0, 1, 3, 4, 5 | open | open | ID 3 hits the enumeration cap; no verdict from uncomputed data |

The ledger goes from {0,1,2,3,4,5,7,9,10} to {0,1,3,4,5}. Excluded means excluded in
the §2 scope — exactly-fixed and up-to-translation actions. Nothing here constructs
an LP(333), and nothing bears on Hadamard order 668.


Four of the nine multiplier classes left open by Ramos, Hulak and de Queiroz
(arXiv:2607.20765) are excluded. IDs 9 and 10 fall to a congruence modulo 8 on
the 9-compression; IDs 2 and 7 fall to the shift-111 certificate already present
in that paper's artifact. The open ledger goes from `{0,1,2,3,4,5,7,9,10}` to
`{0,1,3,4,5}`.

The mathematics is in `lp333-fixed-multiplier-exclusions.pdf`, which is
self-contained apart from its one reference to the upstream paper and its pinned
public artifact, commit `43ddd9107a61197f3b7f91d1233e6dde1097cfbd`.

Scope: the exclusions cover common multipliers both exactly fixed (`a_i =
a_{ui}`) and up to translation. §2 of the paper shows that, for sequences
belonging to an LP(333), every multiplier-with-translation action by one of
these four cyclic groups is translation-conjugate to an exactly-fixed action.
The row-sum-±1 property is what drives it: a translation arising from a
finite-order multiplier relation is not arbitrary, since iterating the relation
forces it into `ker N_g`, which for each of the four groups is exactly
`im(1 - g^-1)`, the set of translations a shift of the sequence can remove. "Open" means undecided, not
feasible. No Legendre pair of length 333 is constructed here, and nothing bears
on other multiplier groups, on pairs with no nontrivial multiplier symmetry, or
on the existence of a Hadamard matrix of order 668.

The shift-111 argument for IDs 2 and 7 is upstream's, not mine; §6 of the paper
sets out what is and is not claimed.

## What is mine and what is not

The mod-8 obstruction and its proof are mine (§3–4), as are the §2 normalization
reduction, three of the four verifiers, and the packaging. The shift-111 certificate
excluding IDs 2 and 7 is upstream's — applied and re-verified here, not re-derived.
AI assistance is itemized in the Acknowledgment; every argument and computation was
checked by me, and remaining errors are mine.

## Contents

| path | |
| --- | --- |
| `lp333-fixed-multiplier-exclusions.pdf` | the paper |
| `lp333-fixed-multiplier-exclusions.tex` | its source |
| `verifiers/lp333_id9_id10_obstruction_verifier.py` | primary verifier, Python |
| `verifiers/lp333_id9_id10_obstruction_verifier.cpp` | primary verifier, C++ |
| `verifiers/lp333_independent_audit.py` | third implementation, written independently of both |
| `verifiers/lp333_affine_normalization_verifier.py` | the §2 translate-normalization check |
| `results/` | JSON summaries of the two results |
| `SHA256SUMS` | digests of everything above |
| `LICENSE`, `LICENSES/` | reuse terms, and the two license texts |

## How the pieces fit

The paper reduces the general action to the exactly-fixed case (§2), derives the
obstruction (§3–4), and hands the claim to the programs: two primary verifiers
(Python and C++, independent implementations), an audit written separately from
both, and the §2 normalization check. SHA256SUMS covers the lot. Two outputs are
controls, not results — ID 7 fails the mod-8 test on purpose, and ID 3 stays honest
about its cap.

The JSON files under `results/` are human-readable records, not machine-checked
certificates: no verifier reads them, and editing one would not cause any check
to fail. Treat the programs, not the JSON, as the computational evidence.

## Checking the computations

No solver, network access, or repository checkout is needed.

```sh
python3 verifiers/lp333_id9_id10_obstruction_verifier.py
python3 verifiers/lp333_independent_audit.py
python3 verifiers/lp333_affine_normalization_verifier.py

g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror \
    verifiers/lp333_id9_id10_obstruction_verifier.cpp -o verifier
./verifier
```

The two primary verifiers print

```
VERIFIED: IDs 9 and 10 excluded in exactly-fixed scope
```

the audit prints `INDEPENDENT AUDIT VERIFIED`, and the normalization check
prints `AFFINE NORMALIZATION VERIFIED`. All four fail closed and exit nonzero
otherwise.

Two verdicts in the output are controls rather than results. ID 7 is reported
`NOT_EXCLUDED_BY_THIS_MOD8_TEST`, which is the point — it is a fully enumerated
negative control for the mod-8 mechanism, and is excluded by the shift-111
argument instead. ID 3 exceeds the enumeration cap and is reported
`UNKNOWN_CONTROL_ENUMERATION_CAP`; it remains open, and no verdict is drawn from
data that was never computed.

Last run: Python 3.10.2 and g++ 13.2.0, all four exit 0.

The C++ verifier is the memory-hungry one, peaking around 700–750 MB resident
(roughly 1.2 GB under AddressSanitizer); the Python programs stay well under
150 MB. Figures vary with platform and toolchain. A kill on a constrained
machine is an out-of-memory condition, not a failed check — the programs report
logical failure by exiting nonzero with a message.

## Rebuilding the paper

```sh
SOURCE_DATE_EPOCH=1784937600 FORCE_SOURCE_DATE=1 TZ=UTC \
    latexmk -pdf lp333-fixed-multiplier-exclusions.tex
```

Eight pages, US Letter, fonts embedded, no unresolved cross-references.

Repeated builds on one toolchain are byte-identical, so the source epoch and
trailer id do their job. Byte identity does not carry across pdfTeX versions or
distributions, though: the shipped PDF was built with MiKTeX pdfTeX, and a
TeX Live build of the same source produces a different digest with identical
rendered pages. Compare pages, not hashes, unless you are on the same toolchain.

## Integrity

All text is UTF-8 with LF line endings. Verify the packet with

```sh
sha256sum -c SHA256SUMS
```

## License

Copyright © 2026 Jiaquan Li.

The four programs under `verifiers/` are licensed under the **GNU General
Public License, version 3 or later**. The paper, its LaTeX source, this README,
and the JSON summaries are licensed under **Creative Commons
Attribution-ShareAlike 4.0 International**. `LICENSE` gives the file-by-file
mapping; the full texts are in `LICENSES/`.

The mathematics itself is not copyrightable — the licenses cover the expression,
so reuse the results freely and share derivatives of the prose and code alike.

## Acknowledgment

AI assistance was used for code generation, literature discovery, and document
preparation. The original derivation and the two primary verifiers were produced
with Claude Opus 5 through Claude Code; the independent audit and the first
typeset draft with OpenAI's GPT-5.6 Sol Pro; and the present document with Claude
Opus 5 again, in a session separate from the research. All mathematical
arguments, citations, computations, and the artifacts derived thereof have been
independently checked by the author, who takes full responsibility for the
mathematical content and for any errors that remain in it.

— Jiaquan Li, 25 July 2026
Independent researcher, unaffiliated.
