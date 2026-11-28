# OEIS A327094, the free 11-ominoes

This project checks whether the minimum area of a connected grid container for all free 11-ominoes is 37. Dhruvik Patel's computational proof is archived on Zenodo. Peter Taylor supplied the 37-cell board. [Computational proof](https://doi.org/10.5281/zenodo.24607588) · [Taylor's construction](https://codegolf.stackexchange.com/a/167973) · [OEIS sequence](https://oeis.org/A327094)

The source candidate pins Lean 4.33.1 and the exact Mathlib revision. Before this hosted replay, Lean had checked the 37-cell construction and 21 of 26 normalized lower-bound cases locally. Five outstanding cases have height and bar row (8, 3), (8, 4), (9, 4), (9, 5) and (10, 5), counting rows from one.

The workflow checks each of the five cases separately and rebuilds the previously checked cases from source. It uses standard GitHub-hosted Ubuntu runners in this public repository. The prerelease stores compiled modules, their checksums, and case-level axiom audits. Later jobs restore them and continue. Individual intervals can finish while the overall proof is still in progress.

During a long run, the workers publish finished modules and import newly checked dependencies from one another. Each worker waits for its active compiler processes to finish before it imports a checkpoint.

For an interval check that exceeds the runner's memory allowance, the hosted build can check each search state separately and join the results with Lean's interval-append theorem. The original theorem statement is preserved. Each checkpoint that uses this change includes the exact Lean source under `checked-source/`, alongside the checked objects.

The final job checks both `A327094.full_minimum : A327094.IsMinimumArea 11 37` and `A327094.eleventhTerm_eq_37 : A327094.eleventhTerm = 37`. A successful final audit publishes `minimum-audited.txt` with the actual declarations and their axioms. [Hosted runs](https://github.com/DhruRules/oeis-a327094/actions/workflows/verify.yml) · [Verification checkpoints](https://github.com/DhruRules/oeis-a327094/releases)

For a separate build, extract `proof-source.zip` and run these commands inside the extracted project with the pinned toolchain installed.

```sh
lake exe cache get
lake build +A327094.ExactValue
lake env lean AuditMinimum.lean
```

The source archive has SHA-256 `8b79556ba433bd363f9e28196625cc52aed076174cd34954a362c9916a7f2a52`.
