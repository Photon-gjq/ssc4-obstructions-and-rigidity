# Verification record · December 15, 2026

Published on [Photon-gjq/ssc4-obstructions-and-rigidity](https://github.com/Photon-gjq/ssc4-obstructions-and-rigidity), public branch [main](https://github.com/Photon-gjq/ssc4-obstructions-and-rigidity/tree/main). The tested code commit is [`cc40257c4c303557cc4aaa18a84c028732b02891`](https://github.com/Photon-gjq/ssc4-obstructions-and-rigidity/commit/cc40257c4c303557cc4aaa18a84c028732b02891). The [hosted workflow](https://github.com/Photon-gjq/ssc4-obstructions-and-rigidity/actions/runs/49456506784) passed both jobs. This record and GitHub math formatting were added in a subsequent documentation commit.

| Check | Result |
| --- | --- |
| Clean Windows Lake build | 15 jobs completed with no warnings |
| Transitive dependencies | 50 public theorems across four modules. Four depend on no axioms. The rest use only a subset of `propext`, `Classical.choice` and `Quot.sound`. |
| Source and coverage guard | Zero `sorry`, `admit`, custom `axiom` or `native_decide`. The audit matched all 50 declarations and reports. |
| Python | 32/32 passed locally, including all 172,032 binary norms. Repeated with Python 3.9.6, SymPy 1.13.1 and mpmath 1.3.0 in a fresh environment. CI used Python 3.12. |
| Public checkout | Cloned without a credential helper and repeated the build, audit and 32 checks successfully. |
| Provenance | [66 note hashes](docs/SOURCES.sha256) checked against the read-only archive. |

## Mathematical corrections and limits

These are corrections to the proposed formulations and safeguards against overreading the archive. They are not claims that all these errors occur in the source notes. See the [claim-by-claim review](docs/AUDIT.md) for locations, assumptions and unresolved checks.

* The cyclic theorem requires an injective disk map for uniqueness and the induced section law on the quotient. The tail bound depends on the input.
* The transverse deck count is tested modulo the gcd of index and order. Infinite order gives a trivial kernel. Exchange parity survives until explicitly eliminated.
* A skew table need not be alternating. The binary norm requires a closed even orbit. Prime divisibility classifies existence of free orientation-preserving actions. The order of a label alone does not decide its divisibility.
* Keep smooth and symplectic isotopies separate, and marked PIC components separate from the moduli space.
* The signed seven-line sum reads the label. The unsigned homology sum gives the top-cell class before applying cuts. No torsion unit or exotic ball action has been exhibited.
* The wrinkle obstruction fixes an entire germ. The punctured-tube argument uses convergence only in handle dimension at most one. The critical Sobolev bound is two-sided without extra Jacobian control.
* The capped character and ordinary families comparisons use specified preprints. The equivariant comparison uses the localized model and allows the constructed index identifications. The spectrum argument requires a finite connective target.
* The December degree theorem gives polynomiality. Additivity and all-energy Gluck vanishing require extra corner and relative gluing inputs respectively. The latter remain conditional. No independent referee certification of the geometric and analytic proofs is claimed.

## Exact local output

From `lean/` after `lake clean`. Every dependency line below was also reproduced by `lake env lean SSC4/AxiomAudit.lean` and compared with the build messages after removing the Lake location prefixes.

~~~text
elan 4.5.0 (36ddaff58 2026-11-30)
Lean (version 4.37.0, x86_64-w64-windows-gnu, commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d, Release)
Lake version 5.0.0-src+8ace68f (Lean version 4.37.0)
~~~

<details>
<summary>Full lake build output including all 50 #print axioms reports</summary>

~~~text
✔ [3/15] Built SSC4.CyclicLiftSplitting (934ms)
✔ [5/15] Built SSC4.TorusDeckKernel (1.1s)
✔ [7/15] Built SSC4.TrilinearCoverNorm (1.1s)
✔ [9/15] Built SSC4.SevenLinesBinaryDiff (728ms)
ℹ [11/15] Built SSC4.AxiomAudit (581ms)
info: SSC4/AxiomAudit.lean:7:0: 'SSC4.Hom.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:8:0: 'SSC4.Hom.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:9:0: 'SSC4.Hom.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:10:0: 'SSC4.System.commute' does not depend on any axioms
info: SSC4/AxiomAudit.lean:11:0: 'SSC4.System.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:12:0: 'SSC4.System.rep_spec' depends on axioms: [Classical.choice]
info: SSC4/AxiomAudit.lean:13:0: 'SSC4.System.lift_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:14:0: 'SSC4.System.lift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:15:0: 'SSC4.System.lift_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:16:0: 'SSC4.System.right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:17:0: 'SSC4.System.lift_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:18:0: 'SSC4.System.lift_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:19:0: 'SSC4.System.consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:20:0: 'SSC4.System.tail_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:21:0: 'SSC4.System.tail_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:22:0: 'SSC4.System.eventual' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:23:0: 'SSC4.System.disk_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:24:0: 'SSC4.System.disk_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:25:0: 'SSC4.System.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:26:0: 'SSC4.System.direct_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:27:0: 'SSC4.System.kernel_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:28:0: 'SSC4.System.kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:29:0: 'SSC4.System.projections' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:30:0: 'SSC4.System.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:31:0: 'SSC4.System.all_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:32:0: 'SSC4.System.trivial_iff_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:33:0: 'SSC4.Deck.kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:34:0: 'SSC4.Deck.lattice_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:35:0: 'SSC4.Deck.cyclic_index' depends on axioms: [propext, Quot.sound]
info: SSC4/AxiomAudit.lean:36:0: 'SSC4.Deck.fourth_power' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:37:0: 'SSC4.Deck.infinite' depends on axioms: [propext, Quot.sound]
info: SSC4/AxiomAudit.lean:38:0: 'SSC4.Deck.displacement_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:39:0: 'SSC4.Skew.diagonal_two' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:40:0: 'SSC4.Skew.diagonal_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:41:0: 'SSC4.Skew.diagonal_last' does not depend on any axioms
info: SSC4/AxiomAudit.lean:42:0: 'SSC4.Skew.diagonal_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:43:0: 'SSC4.Skew.cover_comp' does not depend on any axioms
info: SSC4/AxiomAudit.lean:44:0: 'SSC4.Skew.cover_diagonal' does not depend on any axioms
info: SSC4/AxiomAudit.lean:45:0: 'SSC4.Skew.cover_scaling' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:46:0: 'SSC4.Skew.equal_period' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:47:0: 'SSC4.Skew.cover_restriction' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:48:0: 'SSC4.Binary.even_norm_ne_det' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:49:0: 'SSC4.Seven.chart_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:50:0: 'SSC4.Seven.lift_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:51:0: 'SSC4.Seven.third_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:52:0: 'SSC4.Seven.chart_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:53:0: 'SSC4.Seven.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:54:0: 'SSC4.Seven.seven_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:55:0: 'SSC4.Seven.cycle_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SSC4/AxiomAudit.lean:56:0: 'SSC4.Seven.every_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [13/15] Built SSC4 (554ms)
Build completed successfully (15 jobs).
~~~

</details>

The independent parser and Python runner ended with

~~~text
PASS 50 public theorems, no unapproved dependencies
32/32 passed
~~~
