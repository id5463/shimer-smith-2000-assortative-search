# Shimer and Smith (2000): Assortative Matching and Search

[![Lean Action CI](https://github.com/id5463/shimer-smith-2000-assortative-search/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/id5463/shimer-smith-2000-assortative-search/actions/workflows/lean_action_ci.yml)

Lean 4 / Mathlib (`v4.34.0`) formalization of:

> Robert Shimer and Lones Smith (2000), **"Assortative Matching and Search"**, *Econometrica*, 68(2), 343–370 (MIT Department of Economics Working Paper 97-2a; DOI: `10.1111/1468-0262.00112`).

## Module Overview

- [`ShimerSmithAssortativeSearch.lean`](ShimerSmithAssortativeSearch.lean): Root library module re-exporting the entire formalization.
- [`ShimerSmithAssortativeSearch/Basic.lean`](ShimerSmithAssortativeSearch/Basic.lean): Search-matching primitives (`SearchParams`, `surplus`, `matchingSet`, `BellmanEqOn`, `FlowBalanceEqOn`, `SteadyStateEquilibriumOn`), modularity predicates (`HasIncreasingDifferencesOn`, `LogSupermodularOn`, `LogSubmodularOn`), sorting definitions (`IsLatticePAMOn`, `IsAntiLatticeNAMOn`, `HasConvexSectionsOn`, `HasDiagonalOn`), and Propositions 1–3.
- [`ShimerSmithAssortativeSearch/BeckerCounterexample.lean`](ShimerSmithAssortativeSearch/BeckerCounterexample.lean): Exact 4-type steady-state equilibrium (`becker_equilibrium`) with a symmetric, strictly increasing, strictly supermodular production function whose matching set violates both convex sections and lattice PAM (`becker_supermodular_not_sufficient_for_pam`, `supermodular_not_sufficient_for_sorting`).
- [`ShimerSmithAssortativeSearch/LogSupermodularity.lean`](ShimerSmithAssortativeSearch/LogSupermodularity.lean): Karlin–Rinott / FKG inequalities for finite sums and integrals, $C^2$ log-cross-derivative characterization of log-supermodularity, single-crossing preservation, and monotone conditional expectation theorems.
- [`ShimerSmithAssortativeSearch/Existence.lean`](ShimerSmithAssortativeSearch/Existence.lean): Contraction mapping proof of existence, uniqueness, continuity, uniform bounds, monotonicity, and Lipschitz regularity for the Bellman value function `bellmanValue` given a finite search measure (Lemma 1).
- [`ShimerSmithAssortativeSearch/Sorting.lean`](ShimerSmithAssortativeSearch/Sorting.lean): Bellman envelope derivative (`bellman_hasDerivAt`, `bellman_hasDerivAt_rho`), Theorem 1 (quasiconcavity of surplus and convex matching sections under log-supermodularity and log-submodularity), Theorem 2 (PAM and NAM sufficiency with monotone/antitone boundaries), and concrete smooth witnesses.

## Paper-to-Lean Theorem Mapping

| Paper Result | Lean Declaration(s) | Module |
| --- | --- | --- |
| Search model, surplus, Bellman & flow-balance equations | `SearchParams`, `surplus`, `matchingSet`, `BellmanEq`, `BellmanEqOn`, `FlowBalanceEqOn`, `SteadyStateEquilibrium`, `SteadyStateEquilibriumOn` | `Basic.lean` |
| Supermodularity fails with search frictions (Section 2 counterexample) | `becker_equilibrium`, `becker_diagonal_matching`, `becker_fails_lattice_pam`, `becker_fails_convex_sections`, `becker_supermodular_not_sufficient_for_pam`, `supermodular_not_sufficient_for_sorting` | `BeckerCounterexample.lean` |
| Proposition 1 (Lattice PAM $\implies$ self-matching & convex sections) | `equilibrium_self_matching_of_lattice`, `equilibrium_self_matching_of_latticeOn`, `lattice_implies_convex_sections`, `lattice_implies_convex_sectionsOn`, `equilibrium_lattice_implies_convex_sections` | `Basic.lean` |
| Proposition 2 (Convex sections + diagonal $\iff$ Lattice PAM & monotone bounds) | `symmetric_convex_diagonal_implies_pam`, `symmetric_convex_diagonal_implies_pamOn`, `equilibrium_pam_iff_convex_sections`, `pam_iff_monotone_bounds_of_Icc`, `pam_iff_convex_and_monotone_bounds_of_diag`, `pam_iff_monotone_boundsOn_of_Icc` | `Basic.lean` |
| Proposition 3 (NAM characterization: antitone bounds & anti-lattice) | `nam_iff_antitone_bounds_of_Icc`, `nam_iff_antitone_bounds`, `nam_iff_antitone_boundsOn_of_Icc`, `symmetric_convex_antitone_lower_implies_namOn` | `Basic.lean` |
| Karlin–Rinott / FKG & single-crossing tools (Appendix A) | `karlin_rinott_finset`, `karlin_rinott_integral`, `karlin_rinott_integralOn`, `karlin_rinott_submodular_integral`, `logSupermodularOn_iff_cross_ineq`, `logSupermodularOn_iff_log_cross_deriv_nonneg`, `lspm_single_crossing_finset`, `lspm_single_crossing_integral`, `lspm_monotone_conditional_expectation_integral`, `quasiconcave_of_deriv_single_crossing` | `LogSupermodularity.lean` |
| Lemma 1 (Contraction existence, uniqueness, & Lipschitz regularity of $W_\mu$) | `bellmanGap_exists_unique`, `bellmanResolventOp_contractingWith`, `bellmanValue`, `bellmanValue_continuous`, `bellmanValue_bellmanGap_zero`, `bellman_value_exists_unique`, `bellmanValue_le_bound`, `bellmanValue_monotoneOn`, `bellmanValue_lipschitzOn` | `Existence.lean` |
| Bellman envelope derivative (Section 3, eq. (5)) | `bellman_hasDerivAt`, `bellman_hasDerivAt_rho`, `bellman_hasDerivAt_rho_of_restrict`, `bellmanDerivExpr_continuousOn` | `Sorting.lean` |
| Theorem 1 (Quasiconcavity & convex sections: PAM, strict PAM, NAM) | `surplus_quasiconcave_of_logSupermodular`, `convexSections_of_logSupermodular`, `surplus_quasiconcave_of_strict_logSupermodular`, `surplus_quasiconcave_of_logSubmodular`, `convexSections_of_logSubmodular` | `Sorting.lean` |
| Theorem 2 (Sufficiency for PAM: diagonal, lattice, monotone bounds) | `equilibrium_hasDiagonal_of_logSupermodular`, `pam_of_logSupermodular` | `Sorting.lean` |
| Theorem 2 (Sufficiency for NAM: anti-lattice, antitone bounds) | `nam_of_logSubmodular` | `Sorting.lean` |
| Concrete smooth witnesses (Bellman + full steady state) | `smooth_pam_bellman_witness`, `smooth_pam_steady_state_witness`, `smooth_nam_bellman_witness` | `Sorting.lean` |

## Scope Notes

- **Bellman fixed point vs. general steady-state density existence**: `Existence.lean` formalizes the Banach contraction fixed point `bellmanValue` solving `BellmanEqOn` given any finite unmatched search measure `μ` on `[lo, hi]`, together with uniqueness, continuity, monotonicity, and Lipschitz regularity. A general Schauder/Kakutani fixed-point theorem proving coupled steady-state existence of the unmatched density `u` for arbitrary nonlinear `f` is outside the current scope; coupled steady-state equilibria (`SteadyStateEquilibrium` / `SteadyStateEquilibriumOn`) are instead verified directly by explicit construction in `BeckerCounterexample.lean` and `smooth_pam_steady_state_witness`.
- **Regularity and zero-measure boundary hypotheses**: The envelope derivative (`bellman_hasDerivAt_rho`) and sorting theorems (`Sorting.lean`) work on a compact interval `Set.Icc lo hi` with a continuous Bellman solution `W`, continuous partial derivatives `f_1`, `f_12` on `[lo, hi]^2` satisfying the interior `HasDerivAt` identities and strict sign hypotheses on `(lo, hi)`, and the null-boundary assumption that `{z ∈ [lo, hi] | surplus f W u z = 0}` has `μ`-measure zero for each `u ∈ (lo, hi)`.
- **Axiom hygiene**: All proofs build under Lean 4 (`v4.34.0`) with `relaxedAutoImplicit = false`, targeted Mathlib imports, zero `sorry`/`admit`/`axiom`/`unsafe` occurrences, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

Run the standalone verification script:

```bash
bash verify.sh
```

This checks all `.lean` source files for forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`), runs a full `lake build`, and executes a Lean metaprogram auditing every declaration in the `ShimerSmithAssortativeSearch` namespace for `isUnsafe` and axiom usage.
