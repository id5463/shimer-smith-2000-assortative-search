# Assortative Matching and Search

> **Status**: Planned / Starting formalization this week (initial scaffolding only; proofs not yet started).

- **Authors**: Robert Shimer, Lones Smith (2000)
- **Venue / IDs**: Econometrica, 68(2): 343–370 | MIT WP 97-2a | DOI: 10.1111/1468-0262.00112

## Summary
Proves that Becker's supermodularity is insufficient for positive assortative matching (PAM) under search frictions with continuous types; log-supermodularity of f, f_x, f_xy is required, alongside existence of steady-state search equilibrium.

## Target Theorems (Formalization Roadmap)
- [ ] Lemma 1-3 & Existence (Steady-State Search Equilibrium via Schauder/Kakutani Fixed Point)
- [ ] Theorem 1-2 (Strong Quasiconcavity of Surplus & PAM/NAM Characterization)

## Mathlib4 Prerequisites & Gaps
Mathlib.Topology.MetricSpace.ArzelaAscoli, MeasureTheory.Function.LpSpace; Missing: Infinite-dim Schauder Fixed Point Theorem, Log-supermodular Integral Unimodality Preservation.
