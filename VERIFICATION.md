# Verification status

For balanced binary square matrices the unrestricted row-preserving symmetric repair distance is e + q, where e counts disagreeing unordered pairs and q counts components with an odd number of disagreement edges. Among feasible inputs with three disagreeing pairs and one editable diagonal, the worst minimum distance is 2n − 2 for every n ≥ 3. The paper gives a quadratic-time solver for this restricted class. Distances count ordered entries.

**Paper.** The previous independent AI review examined the central paper arguments and carried out additional finite tests. Human peer review remains open.

**Historical kernel evidence.** SymmetrizationLowerBound proves a row-block lower bound; its verification is described in early notes. TourBalance checks local incidence and compensation. RepairLayers checks secondary propagation rounds. Neither the global extremum nor the matrix-to-trail equivalence has full kernel verification. Selected historical axiom output is preserved in audit/logs. The seven phase-four declarations across both projects reported only propext, Classical.choice and Quot.sound.

**Phase five.** The preserved rebuild stopped during the import of Mathlib.Data.Nat.Prime.Basic because a private cache artifact was unavailable. No successful clean build or axiom audit of the phase-five drafts was found. Files in lean/drafts are work in progress and excluded from the verified-source replay. There is no recorded mathematical counterexample from this attempt.

**Reproduction.** With Lean 4.33.1 and a cached Mathlib v4.33.1 checkout, set MATHLIB_DIR to its directory and run `bash lean/verify.sh` from the project root. The script checks the exact Mathlib commit. To repeat bounded experiments with Python 3.9+, run `python3 experiments/factor_check.py` or `python3 experiments/experiments.py`. The historical outputs are evidence for finite instances. No fresh global Lean check was performed during packaging.

**Packaging check.** A direct Lean 4.33.1 replay of MatrixRepair.lean exited 1. Error recovery printed sorryAx for affected declarations. These are failed checks and excluded from the verified results. See [diagnostics](audit/logs/release-check-MatrixRepair.log).

[Independent AI review scope](audit/ReviewScope.md)
