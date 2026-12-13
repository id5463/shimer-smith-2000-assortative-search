/-
Copyright (c) 2026 Formalization of Shimer & Smith (2000). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShimerSmithAssortativeSearch.Basic
import ShimerSmithAssortativeSearch.BeckerCounterexample
import ShimerSmithAssortativeSearch.LogSupermodularity
import ShimerSmithAssortativeSearch.Existence
import ShimerSmithAssortativeSearch.Sorting

/-!
# Shimer & Smith (2000): Assortative Matching and Search

Root library module re-exporting the formalization of:
- Robert Shimer and Lones Smith (2000), *"Assortative Matching and Search"*,
  **Econometrica**, 68(2): 343–370 (DOI: `10.1111/1468-0262.00112`).

Modules:
- `ShimerSmithAssortativeSearch.Basic`: Search-matching primitives (`SearchParams`, `surplus`,
  `matchingSet`, `BellmanEq`, `FlowBalanceEq`, `SteadyStateEquilibrium`), modularity definitions
  (supermodularity, log-supermodularity, log-submodularity), lattice PAM/NAM, and geometric
  Propositions 1–3.
- `ShimerSmithAssortativeSearch.BeckerCounterexample`: Explicit 4-type steady-state search
  equilibrium refuting Becker's (1973) supermodularity sufficiency for PAM under search frictions.
- `ShimerSmithAssortativeSearch.LogSupermodularity`: Algebraic preservation, discrete and continuous
  Karlin–Rinott integral preservation theorems, `$C^2$` cross-derivative characterizations, and
  Karlin single-crossing / unimodality preservation.
- `ShimerSmithAssortativeSearch.Existence`: Lemma 1 (`bellman_value_exists_unique`) via the
  contractive Bellman resolvent operator, together with value bounds, monotonicity, and Lipschitz
  regularity.
- `ShimerSmithAssortativeSearch.Sorting`: Bellman value envelope derivative (`bellman_hasDerivAt`,
  `bellman_hasDerivAt_rho`), Theorem 1 (quasiconcavity of net surplus and convex matching sections
  for PAM and NAM), Theorem 2 (PAM and NAM sufficiency with monotone/antitone matching bounds), and
  concrete smooth equilibrium witnesses.
-/
