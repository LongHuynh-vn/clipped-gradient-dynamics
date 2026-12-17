# Periodic orbits in per-sample clipped gradient flow

Read [the paper](main.pdf). Its source is [main.tex](main.tex). Compile twice with `pdflatex main.tex` beside `rotation.pdf`.

Run `./verify.sh --full` or `./code/run.sh` from this directory. The checks derive the threshold, expansion coefficients, remainder bounds and balancing identity, then reproduce Figure 1 in a temporary directory. The figure illustrates the dynamics at condition number 64. The near-threshold proof uses a different analytic family. For the algebra alone run `./verify.sh`.

Tested with Python 3.15.2, SymPy 1.14.0, NumPy 2.5.4, SciPy 1.18.1 and Matplotlib 3.11.2. Set `PYTHON` to select an interpreter. Keep assertions enabled. Font and library versions can change figure bytes. All computations run offline.

## Lean

The [`lean/`](lean) folder checks 653 statements from the paper with Lean 4 and Mathlib v4.37.0, using only the standard axioms. All three parts of Theorem 1 are formalized with no extra hypothesis. Part (1) is `periodic_clipped_const_eigenvalues`. Parts (2) and (3) are single statements for every dimension d ≥ 3, every B > 5 + 4√2 and every c > 0 (`sharpness_poincare`, `mean_isotropy_poincare`), with hyperbolicity as defined in the paper: the return map of a C¹ section transverse to the orbit has all its eigenvalues strictly inside the unit disc. Nearby trajectories converge to the orbit with asymptotic phase (`paper_orbit_phase`). The paper's limit argument for part (3) is formalized as well (`balanced_branch`). See [`lean/STATEMENTS.md`](lean/STATEMENTS.md) for the exact statements. To check, run `lake exe cache get` and then `lake build` inside `lean/`.

## License

The code in `code/`, `verify.sh` and `lean/` is released under the MIT License (see [LICENSE](LICENSE)). The paper (`main.tex`, `main.pdf`, `rotation.pdf`) is not covered by this license.
