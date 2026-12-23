# Periodic orbits in per-sample clipped gradient flow

Read [the paper](main.pdf). Its source is [main.tex](main.tex). Compile three times with `pdflatex main.tex` beside `rotation.pdf` and `mechanism.pdf`.

Run `./verify.sh --full` or `./code/run.sh` from this directory. The full run checks the exact algebraic margins and Taylor expansions, runs the static Lean map audit (`code/check_lean_map.py`), tests the two-plane bound, surface transport, orbits in dimensions three and four, and planar convergence (each with negative controls), and reproduces both figures (`rotation.pdf` and `mechanism.pdf`) in a temporary directory. Figure 1 illustrates the dynamics at condition number 64; the near-threshold proof uses a separate analytic family. For the fast algebraic and static Lean checks alone, run `./verify.sh`.

Tested offline with Python 3.13.7, SymPy 1.14.0, NumPy 2.2.6, SciPy 1.16.1 and Matplotlib 3.10.5. Set `PYTHON` to select an interpreter (otherwise `code/run.sh` looks for a Python with those packages installed). Keep assertions enabled. Font and library versions can change figure bytes.

## Lean

The [`lean/`](lean) folder contains 653 Lean 4 theorems (Mathlib v4.37.0) that prove Theorem 1 and its supporting lemmas, using only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All three parts of Theorem 1 are formalized with no extra hypothesis. Part (1) is `periodic_clipped_const_eigenvalues`. Parts (2) and (3) are single statements for every dimension d ≥ 3, every B > 5 + 4√2 and every c > 0 (`sharpness_poincare`, `mean_isotropy_poincare`), with hyperbolicity as defined in Section 1.1 of the paper: the return map of a C¹ section transverse to the orbit has all its eigenvalues strictly inside the unit disc. Trajectories starting near the orbit converge to it exponentially fast with asymptotic phase (`paper_orbit_phase`). The paper's limit argument for part (3) is formalized as well (`balanced_branch`). Section 4 of the paper (circulation integrability, averaged speed decay, planar convergence, and asymptotics of the cycle) is not formalized. See [`lean/STATEMENTS.md`](lean/STATEMENTS.md) for the exact statements. To check with Lean, run `lake exe cache get` and then `lake build` inside `lean/`.

## License

The code in `code/`, `verify.sh` and `lean/` is released under the MIT License (see [LICENSE](LICENSE)). The paper (`main.tex`, `main.pdf`, `rotation.pdf`, `mechanism.pdf`) is not covered by this license.
