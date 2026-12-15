# Smooth Schoenflies in dimension four

[![Verification](https://github.com/Photon-gjq/ssc4-obstructions-and-rigidity/actions/workflows/ci.yml/badge.svg)](https://github.com/Photon-gjq/ssc4-obstructions-and-rigidity/actions/workflows/ci.yml)

**SSC4 remains open.** Does every smooth embedding of the three-sphere in the standard four-sphere cut it into two standard smooth balls? This repository claims neither a proof nor a counterexample. For the distinction from smooth Poincaré, see [Ren's discussion of the two problems](https://web.stanford.edu/~qren18/blog/s4pc/2026-12-05-initial-thoughts.html).

Let $U$ be the group of units in the oriented connected-sum monoid of homotopy four-spheres. Capping the two sides gives inverse elements. Conversely, a sum identified with the standard sphere exhibits a separating neck. Thus SSC4 asks whether $U=0$. The point of working with units is that a proposed detector must respect the constraints imposed by an actual inverse.

## What is established here?

| Evidence | Where to start | Scope |
| --- | --- | --- |
| **Lean 4 verified** | [Four modules](lean/SSC4.lean) and [axiom reports](lean/SSC4/AxiomAudit.lean) | 50 public theorems, zero proof holes and zero custom axioms. The hypotheses are explicit. |
| **Unconditional topology arguments** | [Five structural results](docs/THEOREMS.md) and [source audit](docs/AUDIT.md) | Paper arguments about cyclic lifts, tori, actions, symplectic forms, metrics and higher homotopy. “Unconditional” includes implications from a hypothetical nonzero unit. |
| **No-go registry** | [Six obstruction cards](docs/OBSTRUCTIONS.md) | Each gives the attempted construction, precise barrier, proof sketch and remaining gap. Start with the critical Hessian estimate or finite connective targets. |
| **Conditional warnings** | [Spin monopole comparisons](docs/OBSTRUCTIONS.md#4-what-the-spin-monopole-comparisons-forget) and [Airy degrees](docs/OBSTRUCTIONS.md#6-airy-degrees-torsion-and-the-gluck-change-of-marking) | External preprint inputs are identified separately. The all-energy Gluck conclusion additionally needs a relative gluing argument. |
| **Reproducible calculations** | [32 Python checks](python/) and [runner](python/run_all.py) | Symbolic identities, finite enumerations and seeded samples. These do not certify any smooth realization or analytic estimate. |

### What Lean proves

* [Cyclic lift splitting](lean/SSC4/CyclicLiftSplitting.lean) constructs the unique fixed lift and integral coefficient, proves the direct sum, and reduces triviality to injectivity of $`L_2-1`$. The disk map must be injective.
* [Deck kernel](lean/SSC4/TorusDeckKernel.lean) starts with the freedom to change a lattice lift. Its result uses $`\gcd(d,m)`$, including $m=0$ for infinite order.
* [Trilinear restriction and norm](lean/SSC4/TrilinearCoverNorm.lean) handles repeated entries without dividing by two. For a binary linear map with $M^{2k}=1$, the norm of a symmetric trilinear form over $2k$ terms cannot equal the determinant. The proof uses the halfway involution. An [independent enumeration](python/check_free_norm.py) tests 168 matrices against 1,024 tables apiece.
* [Seven binary lines](lean/SSC4/SevenLinesBinaryDiff.lean) separates the signed path calculation from the unsigned sum of order-two homology classes. For every lift with nonzero total, some cyclic restriction is nonzero.

The geometric input to each theorem is described in the reports. No Lean declaration asserts a fact about an actual diffeomorphism group, moduli space or embedded sphere.

## Run the checks

Install [elan](https://github.com/leanprover/elan) and Python 3.9 or later. Use a virtual environment for Python. From the repository root run

~~~sh
python -m pip install -r python/requirements.txt
cd lean
lake build
python audit.py
cd ..
python python/run_all.py
~~~

The [toolchain file](lean/lean-toolchain) selects Lean 4.37.0. The first Lake invocation can download the compiler. The project imports only Lean's standard distribution. In a Windows PowerShell session where elan is installed but unavailable, run the following first.

~~~powershell
$env:Path = "$HOME\.elan\bin;$env:Path"
~~~

The default build imports the audit. The [checker](lean/audit.py) independently reruns the dependency reports, compares names against public source declarations and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. [CI](.github/workflows/ci.yml) runs both suites. The [verification record](FINAL_SUMMARY.md) includes the clean build transcript.

## Provenance and review

The source project is the December 14, 2026 `ssc4-astra63` research archive. Project attribution credits GPT-6.3-Astra for AI-assisted exploration and Architect for curation and audit. This edition supplies new Lean proofs, a claim-by-claim source review and a selection of the archive's calculation scripts. The source review was AI-assisted. No independent human referee report or author endorsement is claimed. The [audit](docs/AUDIT.md) records the limits of the review and identifies the source versions by hash.

[MIT license](LICENSE) for the repository material. Cited papers and external software retain their own terms.
