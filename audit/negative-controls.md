# Publication audit controls

`publication-controls.py` runs the distribution's complete `Audit.lean` and `CheckTarget.lean` against the built Maxwell library. It then copies both checkers without modification into fresh temporary Lean fixtures and uses the project's pinned Lake environment for its Lean executable and dependency search path. The fixtures cannot import the real compiled Maxwell library. They use toy propositions and the same declaration names and type shape as the checker expects, so deliberate failures test checker behavior without editing the Maxwell proofs or dependencies.

From the built package root, run `python3 audit/publication-controls.py`. Use `--project` if running from another directory. The harness expects a pinned build to be available locally and uses only Python’s standard library.

| Fixture | `Audit.lean` | `CheckTarget.lean` |
|---|---|---|
| Actual Maxwell library | Pass | Pass |
| Clean synthetic baseline | Pass | Pass |
| An on-disk `Maxwell.Omitted` source absent from the umbrella import | Reject with the missing-source diagnostic and module name | Pass |
| An unconditional target whose proof depends on a private axiom via a private bridge theorem | Reject with the unapproved-axioms diagnostic and private axiom name | Reject with the unapproved-axioms diagnostic and private axiom name |
| Only a conditional theorem with the named target as its conclusion | Pass | Reject with the missing unconditional target diagnostic |

All ten checks behaved as shown with Lean 4.27.0. The harness exited 0.

A rejection requires a positive process exit status and the expected Lean error, including a case-specific name when relevant. Compilation errors, unexpected audit errors and timeouts fail the harness. These controls exercise source coverage, transitive axiom reporting and exact type matching. They complement the actual kernel checks and do not independently verify the theorem’s mathematics.
