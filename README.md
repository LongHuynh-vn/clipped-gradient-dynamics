# Periodic orbits in per-sample clipped gradient flow

Read [the paper](main.pdf). Its source is [main.tex](main.tex). Compile twice with `pdflatex main.tex` beside `rotation.pdf`.

Run `./verify.sh --full` or `./code/run.sh` from this directory. The checks derive the threshold, expansion coefficients, remainder bounds and balancing identity, then reproduce Figure 1 in a temporary directory. The figure illustrates the dynamics at condition number 64. The near-threshold proof uses a different analytic family. For the algebra alone run `./verify.sh`.

Tested with Python 3.15.2, SymPy 1.14.0, NumPy 2.5.4, SciPy 1.18.1 and Matplotlib 3.11.2. Set `PYTHON` to select an interpreter. Keep assertions enabled. Font and library versions can change figure bytes. All computations run offline.

## Lean

The [`lean/`](lean) folder checks 277 statements from the paper with Lean 4 and Mathlib v4.37.0, using only the standard axioms. It covers the trace and skew estimates, the Stokes identity and the area argument of Theorem 1(1), the remainder estimates of Proposition 3, and the periodic orbit of Theorem 1(2) with its attraction inside the invariant plane. Theorem 1(1) is proved under one stated hypothesis that Mathlib does not yet provide: smooth globally Lipschitz vector fields have global flows that are twice continuously differentiable in time and initial point. Attraction off the invariant plane and Theorem 1(3) are not fully formalized. See [`lean/STATEMENTS.md`](lean/STATEMENTS.md) for the exact scope. To check, run `lake exe cache get` and then `lake build` inside `lean/`.

## License

The code in `code/`, `verify.sh` and `lean/` is released under the MIT License (see [LICENSE](LICENSE)). The paper (`main.tex`, `main.pdf`, `rotation.pdf`) is not covered by this license.
