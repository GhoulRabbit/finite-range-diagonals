# Diagonals of enumerable equivalence relations

This development uses Lean 4 with mathlib. Start with [DiagMain.lean](DiagMain.lean). Its theorem Diag.Spec.classification proves both directions of the comparison for single calls to continuous positive families. A finite class floor is encoded by some m and an infinite floor by none. A cap can be fixed, finite with no given bound, or free.

Two observations are used throughout. View describes events seen by time n on the first n rows. Match fixes n entire row states, including permanent silences. A family is positive if membership of any given pair is open for View. A decoder must work continuously on every legal pair. For the product theorem the input is a single stream of interleaved tables. Diag.Power.no_compression proves that s tests require at least s oracle relations, even with arbitrary labels on the source answer. The proofs do not require a computable enumeration of the valid representatives.

| Argument | Lean module | Audited declarations |
| --- | --- | --- |
| Finite observations and compactness | [DiagPrefix.lean](DiagPrefix.lean) | `fuse`, `dense_meet`, `often_colour`, `accumulate`, `common`, `Match.self`, `Match.symm`, `Match.trans`, `Match.cut` |
| Finite observations and compactness | [DiagSignal.lean](DiagSignal.lean) | `prompt_blank`, `prompt_match`, `prompt_forbid`, `clash`, `Uses.bound`, `uses_mono`, `Forbid.unique`, `Match.view` |
| Finite observations and compactness | [DiagRegular.lean](DiagRegular.lean) | `Family.regular_near`, `Family.Regular.secure`, `Family.Regular.secure_set`, `Family.possible`, `Family.regular_blank`, `Family.regular_late`, `Family.closed` |
| Finite observations and compactness | [DiagBound.lean](DiagBound.lean) | `Family.bounded_patch` |
| Local restriction and range obstruction | [DiagPatch.lean](DiagPatch.lean) | `from_zero`, `Patch.finite_to_patch`, `Patch.fixed_to_patch`, `Patch.Accepts.reply`, `Patch.default_response`, `Patch.join_left`, `Patch.join_right` |
| Local restriction and range obstruction | [DiagAnchors.lean](DiagAnchors.lean) | `View.cut`, `Patch.two`, `Patch.extend_set`, `Patch.persistent`, `Patch.extra`, `Patch.block`, `Patch.Block.domain` |
| Local restriction and range obstruction | [DiagRange.lean](DiagRange.lean) | `Patch.together`, `Patch.compact_palette`, `Patch.impossible`, `adjacent`, `finite_range` |
| Local restriction and range obstruction | [DiagApply.lean](DiagApply.lean) | `decode_continuous`, `strict_step`, `strict_finite` |
| Functional graphs and exclusion arrays | [DiagEdges.lean](DiagEdges.lean) | `separate`, `components_open`, `reach_edge`, `sinks` |
| Functional graphs and exclusion arrays | [DiagUniversal.lean](DiagUniversal.lean) | `Universal.slot_injective`, `Universal.unique`, `Universal.sink`, `Universal.transversal`, `Universal.open_event`, `Universal.positive`, `Universal.raw_avoid`, `Universal.decode` |
| Closed-advice obstructions | [DiagAdvice.lean](DiagAdvice.lean) | `Advice.obstruct` |
| Closed-advice obstructions | [DiagCounts.lean](DiagCounts.lean) | `Counts.count_full`, `Counts.count_hole`, `Counts.stable`, `Counts.obstruction` |
| Closed-advice obstructions | [DiagInfinite.lean](DiagInfinite.lean) | `infinite_classes`, `Sparse.sparse_test`, `Sparse.later`, `Sparse.covers`, `Sparse.lost_somewhere`, `Sparse.obstruction` |
| Closed-advice obstructions | [DiagFloors.lean](DiagFloors.lean) | `Wide.choose`, `Wide.lost`, `Wide.unique`, `Wide.replay`, `Wide.strict_floor` |
| Positive single-call construction | [DiagSingleton.lean](DiagSingleton.lean) | `Closed.move`, `Closed.exists_survivor`, `Closed.unique`, `Closed.excluded`, `Closed.wins`, `Closed.reject`, `View.flip`, `View.join`, `Closed.visible` |
| Positive single-call construction | [DiagColumns.lean](DiagColumns.lean) | `Column.back`, `Column.base`, `Column.eqv`, `Column.keep`, `Column.reveals`, `Column.projects`, `Column.costs`, `Column.tracks`, `Column.zero_on_change`, `Column.positive` |
| Positive single-call construction | [DiagBoost.lean](DiagBoost.lean) | `Wide.good_number`, `Wide.signals`, `Wide.persist`, `Wide.graph_open`, `Wide.positive_lifted`, `Wide.large`, `Wide.recovers`, `Wide.extract_open` |
| Comparison theorem | [DiagSpec.lean](DiagSpec.lean) | `Cap.grant`, `Cap.relax`, `Cap.cut`, `Cap.finite_of_ne`, `Spec.two`, `Spec.cut`, `Spec.shorter` |
| Comparison theorem | [DiagLower.lean](DiagLower.lean) | `Spec.fixed_test`, `Spec.finite_test`, `Spec.range_test`, `Spec.floor_test`, `Spec.necessity` |
| Comparison theorem | [DiagMain.lean](DiagMain.lean) | `Spec.direct`, `Spec.promote`, `Spec.sufficiency`, `Spec.classification` |
| Integer comparisons | [DiagExamples.lean](DiagExamples.lean) | `Spec.rect_iff`, `Spec.ordered_pair`, `Spec.crossed_pair` |
| Products and delayed attachments | [DiagPanels.lean](DiagPanels.lean) | `Power.panel_row`, `Power.no_hole`, `Power.legal`, `Power.same`, `Power.inside`, `Power.near`, `Power.spoil` |
| Products and delayed attachments | [DiagSync.lean](DiagSync.lean) | `Power.synchronize`, `Power.large_sync`, `Power.small_sync`, `Power.boards` |
| Products and delayed attachments | [DiagChambers.lean](DiagChambers.lean) | `Power.patch`, `Power.loses`, `Power.holds`, `Power.start` |
| Products and delayed attachments | [DiagJump.lean](DiagJump.lean) | `Power.conflict`, `Power.jump` |
| Products and delayed attachments | [DiagPowers.lean](DiagPowers.lean) | `Power.advance`, `Power.no_compression` |
| Repeat decoder and one-batch determination | [DiagRepeat.lean](DiagRepeat.lean) | `Universal.length_record`, `Universal.obtained`, `Universal.fresh`, `Universal.repeat_by`, `Universal.first`, `Universal.bounded_decode`, `Universal.agree_history`, `Universal.replay`, `Universal.continuous_at` |
| Repeat decoder and one-batch determination | [DiagSpeculation.lean](DiagSpeculation.lean) | `Universal.menus_complete`, `Universal.eventual` |
| Finite certificates and the program diagonal | [DiagBatch.lean](DiagBatch.lean) | `Batch.old`, `Batch.new`, `Batch.Frame.pad`, `Batch.Frame.extend`, `Batch.Frame.one_bad`, `Batch.Frame.often_safe`, `Batch.Frame.good_vote` |
| Finite certificates and the program diagonal | [DiagVote.lean](DiagVote.lean) | `Batch.Tree.many`, `Batch.Tree.votes`, `Batch.Tree.eliminate` |
| Finite certificates and the program diagonal | [DiagPrograms.lean](DiagPrograms.lean) | `Batch.diagonal_round`, `Batch.expensive` |

The formal lower bound for rounds assumes a computable enumeration of finite certificate outputs for the family of truncated query trees. The proof that each oracle machine supplies such an enumeration is in Section 6 of the [paper](../paper.pdf). The paper also proves the identification with represented names, the computability of the positive reductions, the range comparison with variable finite batches, the extra avoidance factors in the strict-power theorem, and the results about countable parallelization, Turing degrees, and reverse mathematics. Section 9 maps the formal statements to the paper.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 163 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

