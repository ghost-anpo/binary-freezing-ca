# Reviewing the formalization

The [README](README.md) states the result and gives build instructions. Start with a clean checkout and compare the formal definitions with the mathematical problem independently of the build result.

## Reconstruct the statement

Start with `BinaryCA.step`, `input`, `predict`, `Tree.eval`, `Solves`, `CC` and `tight`. Write down the theorem they actually express, including the order of the quantifiers, before comparing it with the intended statement. Look for weaker definitions, vacuous hypotheses, accidental restrictions on the input and dependencies on unproved assumptions.

Two correspondences require mathematical review beyond the integer inequalities.

- **Fields and finite inputs.** Each player supplies a function on the whole lattice. Only its own half of the finite box contributes to the initial configuration. A field protocol must solve every pair of fields, so each player can locally extend its finite input by zeros. Conversely, a protocol on finite inputs can discard the unused parts of either field. Check both cost-preserving directions, including what a message function can see.
- **Messages and bit strings.** A node specifies the speaker and an alphabet of size at most two to the power of its bit cost. The current node is determined by the transcript. A fixed-length code represents each such message. Conversely, a binary decision tree can use one-bit messages, padding unused budget at a leaf. Check zero-cost messages, early termination and the requirement that the leaf specify a public answer.

## Try to falsify the argument

| Check | Questions |
| --- | --- |
| Dynamics | Does `step` compare opposite neighbors separately on each axis? Does a true site stay true? Does `local_run` justify the extension outside the box? |
| Encoding | Can each side form its input independently? Are zero-based letters, physical distances, spacing and the initially dark plane consistent? |
| First arrival | Check the source hypotheses against `source_laws`. What if there is no mismatch, several earliest sources tie, or a potential interfering neighbor has a negative coordinate? |
| Lower bound | Does the rectangle argument apply to every deterministic interactive protocol? Are all diagonal word pairs distinguished even though their common answer is zero? |
| Upper bound | Does each announcement depend only on local input and the public log? Check events at time zero, simultaneous events, unreported ports and the final answer. Does the cost include both players' reports? |
| Parameters | Check the empty transverse tuple when dimension is one, the horizon threshold, integer logarithms, and dependence of the constants on dimension. |
| Trust | Inspect the toolchain, dependency revisions, all source files, and `Audit.lean` itself. Verify the declarations independently of the audit output. |

As a small check of the conventions, take dimension 2, three data rows at heights 0, 2, 4, and distances (2, 1, 3) and (2, 3, 3) in increasing height order. Predict the first time the origin becomes one. Then make the two words identical. This exercise tests the encoding convention only.

## Suggested report

Record the toolchain, commands, build and test results, and whether any dependency cache was reused. Separate proof defects from discrepancies in the model, gaps in the informal interpretation, and documentation issues. For each finding, give its severity, file and declaration, the exact failed implication or a reproducer, and its effect on the theorem. List any remaining unverified claims. A successful build alone does not establish the correspondence between the formal definitions and the intended problem.
