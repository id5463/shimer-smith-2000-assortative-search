/-
Copyright (c) 2026 Formalization of Shimer & Smith (2000). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShimerSmithAssortativeSearch.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases

/-!
# Counterexample to Becker (1973) Under Search Frictions

In Becker (1973), strict supermodularity (`HasIncreasingDifferences`) of the production function
`f` is sufficient for Positive Assortative Matching (PAM). Shimer & Smith (2000, Section 3.2)
show that this fails in a search-matching equilibrium: even when `f` is symmetric, strictly
positive, strictly increasing, and strictly supermodular, the steady-state matching set `M`
can violate both the lattice PAM property (`IsLatticePAM`) and convex sections
(`HasConvexSections`).

This module constructs an explicit exact rational 4-type steady-state search equilibrium
`(beckerParams, beckerF, Measure.count, beckerEll, beckerW, beckerU)` satisfying:
* `StrictSupermodular beckerF` (hence `HasIncreasingDifferences beckerF`), symmetry,
  strict positivity, and strict monotonicity in both arguments.
* Exact `SteadyStateEquilibrium` (both `BellmanEq` and `FlowBalanceEq` hold literally).
* Every type matches with itself (`HasDiagonal M`), yet `M(0) = {0, 3}` is non-convex
  and `¬ IsLatticePAM M` (`(0, 3) ∈ M` and `(1, 1) ∈ M`, while `(0, 1) ∉ M`).
-/

open MeasureTheory Set

namespace ShimerSmithAssortativeSearch

/-- Search parameters `r = 1`, `α = 1`, `δ = 5` (so `κ = 1 / 12`). -/
noncomputable def beckerParams : SearchParams where
  r := 1
  α := 1
  δ := 5
  hr := by norm_num
  hα := by norm_num
  hδ := by norm_num

@[simp]
theorem beckerParams_kappa : beckerParams.kappa = 1 / 12 := by
  unfold SearchParams.kappa beckerParams
  norm_num

/-- Explicit 4-type symmetric, strictly increasing, strictly supermodular production function. -/
def beckerF : Fin 4 → Fin 4 → ℝ
  | 0, 0 => 2
  | 0, 1 => 3
  | 0, 2 => 7
  | 0, 3 => 12
  | 1, 0 => 3
  | 1, 1 => 7
  | 1, 2 => 25
  | 1, 3 => 32
  | 2, 0 => 7
  | 2, 1 => 25
  | 2, 2 => 45
  | 2, 3 => 59
  | 3, 0 => 12
  | 3, 1 => 32
  | 3, 2 => 59
  | 3, 3 => 75

/-- Total population density `ℓ` per type. -/
noncomputable def beckerEll : Fin 4 → ℝ
  | 0 => 16 / 5
  | 1 => 18 / 5
  | 2 => 9 / 5
  | 3 => 11 / 5

/-- Steady-state unmatched distribution `u*`. -/
def beckerU : Fin 4 → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | 3 => 1

/-- Steady-state unmatched value function `W*`. -/
noncomputable def beckerW : Fin 4 → ℝ
  | 0 => 43 / 144
  | 1 => 26 / 9
  | 2 => 1163 / 144
  | 3 => 1573 / 144

theorem beckerF_symm : ∀ i j : Fin 4, beckerF i j = beckerF j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem beckerF_pos : ∀ i j : Fin 4, 0 < beckerF i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [beckerF]

theorem beckerF_strictMono_right : ∀ i j₁ j₂ : Fin 4, j₁ < j₂ → beckerF i j₁ < beckerF i j₂ := by
  intro i j₁ j₂ hj
  fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [beckerF] <;> norm_num

theorem beckerF_strictSupermodular : StrictSupermodular beckerF := by
  intro x₁ x₂ y₁ y₂ hx hy
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
    simp_all [beckerF] <;> norm_num

theorem beckerF_supermodular : HasIncreasingDifferences beckerF :=
  strictSupermodular_imp_hasIncreasingDifferences beckerF_strictSupermodular

theorem beckerU_nonneg : ∀ i : Fin 4, 0 ≤ beckerU i := by
  intro i; fin_cases i <;> norm_num [beckerU]

theorem beckerU_pos : ∀ i : Fin 4, 0 < beckerU i := by
  intro i; fin_cases i <;> norm_num [beckerU]

theorem beckerEll_pos : ∀ i : Fin 4, 0 < beckerEll i := by
  intro i; fin_cases i <;> norm_num [beckerEll]

/-- Exact characterization of the equilibrium matching set `M* = matchingSet beckerF beckerW`:
`M*(0) = {0, 3}`, `M*(1) = {1, 2, 3}`, `M*(2) = {1, 2, 3}`, `M*(3) = {0, 1, 2, 3}`. -/
def beckerTargetMatch (i j : Fin 4) : Bool :=
  match i, j with
  | 0, 0 => true
  | 0, 1 => false
  | 0, 2 => false
  | 0, 3 => true
  | 1, 0 => false
  | 1, 1 => true
  | 1, 2 => true
  | 1, 3 => true
  | 2, 0 => false
  | 2, 1 => true
  | 2, 2 => true
  | 2, 3 => true
  | 3, 0 => true
  | 3, 1 => true
  | 3, 2 => true
  | 3, 3 => true

theorem becker_matching_iff (i j : Fin 4) :
    (i, j) ∈ matchingSet beckerF beckerW ↔ beckerTargetMatch i j = true := by
  simp only [mem_matchingSet, surplus]
  fin_cases i <;> fin_cases j <;> norm_num [beckerF, beckerW, beckerTargetMatch]

private theorem setIntegral_count_fin4 (s : Set (Fin 4)) [DecidablePred (· ∈ s)]
    (g : Fin 4 → ℝ) :
    ∫ y in s, g y ∂Measure.count = ∑ y ∈ Finset.univ.filter (· ∈ s), g y := by
  have hs : s = ((Finset.univ.filter (· ∈ s) : Finset (Fin 4)) : Set (Fin 4)) := by
    ext y; simp
  have hint : IntegrableOn g (Finset.univ.filter (· ∈ s) : Set (Fin 4)) Measure.count := by
    have hUnion : (Finset.univ.filter (· ∈ s) : Set (Fin 4)) =
        ⋃ y ∈ Finset.univ.filter (· ∈ s), ({y} : Set (Fin 4)) := by
      ext y; simp
    rw [hUnion]
    exact integrableOn_finset_iUnion.mpr fun y _ =>
      integrableOn_singleton (by simp)
  conv_lhs => rw [hs]
  rw [setIntegral_finset _ hint]
  simp

private theorem setIntegral_withDensity_count_fin4 (s : Set (Fin 4)) [DecidablePred (· ∈ s)]
    (u g : Fin 4 → ℝ) (hu : ∀ y, 0 ≤ u y) :
    ∫ y in s, g y ∂(Measure.count.withDensity (fun y => ENNReal.ofReal (u y))) =
      ∑ y ∈ Finset.univ.filter (· ∈ s), u y * g y := by
  have hmeas : Measurable (fun y : Fin 4 => ENNReal.ofReal (u y)) := .of_discrete
  have htop : ∀ᵐ y ∂(Measure.count.restrict s), ENNReal.ofReal (u y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul' s hmeas htop g]
  have hcongr : ∫ y in s, (ENNReal.ofReal (u y)).toReal • g y ∂Measure.count =
      ∫ y in s, u y * g y ∂Measure.count := by
    refine setIntegral_congr_fun (.of_discrete) fun y _ => ?_
    simp [ENNReal.toReal_ofReal (hu y)]
  rw [hcongr, setIntegral_count_fin4 s (fun y => u y * g y)]

theorem becker_bellman_eq :
    BellmanEq beckerParams beckerF
      (Measure.count.withDensity (fun y => ENNReal.ofReal (beckerU y))) beckerW := by
  intro i
  classical
  rw [setIntegral_withDensity_count_fin4 _ beckerU _ beckerU_nonneg]
  have hfilt : Finset.univ.filter (· ∈ matchingSection (matchingSet beckerF beckerW) i) =
      Finset.univ.filter (fun j => beckerTargetMatch i j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_matchingSection]
    exact becker_matching_iff i j
  rw [hfilt, Finset.sum_filter, beckerParams_kappa]
  simp only [beckerParams, surplus]
  fin_cases i <;>
    norm_num [Fin.sum_univ_four, beckerTargetMatch, beckerF, beckerW, beckerU]

theorem becker_flow_balance_eq :
    FlowBalanceEq beckerParams Measure.count beckerEll
      (matchingSet beckerF beckerW) beckerU := by
  intro i
  classical
  rw [setIntegral_count_fin4 _ beckerU]
  have hfilt : Finset.univ.filter (· ∈ matchingSection (matchingSet beckerF beckerW) i) =
      Finset.univ.filter (fun j => beckerTargetMatch i j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_matchingSection]
    exact becker_matching_iff i j
  rw [hfilt, Finset.sum_filter]
  simp only [beckerParams]
  fin_cases i <;>
    norm_num [Fin.sum_univ_four, beckerTargetMatch, beckerEll, beckerU]

/-- Verified coupled steady-state search equilibrium for the Becker counterexample. -/
theorem becker_equilibrium :
    SteadyStateEquilibrium beckerParams beckerF Measure.count beckerEll beckerW beckerU :=
  ⟨beckerU_nonneg, becker_bellman_eq, becker_flow_balance_eq⟩

/-- Every type matches with itself in the Becker counterexample. -/
theorem becker_diagonal_matching : HasDiagonal (matchingSet beckerF beckerW) := by
  intro i
  rw [becker_matching_iff]
  fin_cases i <;> rfl

/-- The equilibrium matching set fails the lattice PAM property:
`(0, 3) ∈ M` and `(1, 1) ∈ M`, with `0 ≤ 1` and `1 ≤ 3`, yet `(0, 1) ∉ M`. -/
theorem becker_fails_lattice_pam : ¬ IsLatticePAM (matchingSet beckerF beckerW) := by
  intro hpam
  have h03 : (0, (3 : Fin 4)) ∈ matchingSet beckerF beckerW := (becker_matching_iff 0 3).mpr rfl
  have h11 : (1, (1 : Fin 4)) ∈ matchingSet beckerF beckerW := (becker_matching_iff 1 1).mpr rfl
  have h01 : (0, (1 : Fin 4)) ∈ matchingSet beckerF beckerW :=
    (hpam (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 3) h03 h11).1
  rw [becker_matching_iff] at h01
  simp [beckerTargetMatch] at h01

/-- The equilibrium matching set has a non-convex section `M(0) = {0, 3}`:
`0 ∈ M(0)`, `3 ∈ M(0)`, `0 ≤ 1 ≤ 3`, yet `1 ∉ M(0)`. -/
theorem becker_fails_convex_sections : ¬ HasConvexSections (matchingSet beckerF beckerW) := by
  intro hconv
  have h00 : (0 : Fin 4) ∈ matchingSection (matchingSet beckerF beckerW) 0 :=
    (becker_matching_iff 0 0).mpr rfl
  have h03 : (3 : Fin 4) ∈ matchingSection (matchingSet beckerF beckerW) 0 :=
    (becker_matching_iff 0 3).mpr rfl
  have h01 : (1 : Fin 4) ∈ matchingSection (matchingSet beckerF beckerW) 0 :=
    (hconv 0).out h00 h03 ⟨by decide, by decide⟩
  rw [mem_matchingSection, becker_matching_iff] at h01
  simp [beckerTargetMatch] at h01

/-- **Becker (1973) Counterexample under Search Frictions (Shimer & Smith 2000, Section 3.2)**:
There exists a steady-state search equilibrium `(p, f, ν, ℓ, W, u)` where `f` is symmetric,
strictly positive, strictly increasing, and strictly supermodular (`StrictSupermodular`), and
every type matches with itself, yet PAM fails: the equilibrium matching set violates both
`IsLatticePAM` and `HasConvexSections`. -/
theorem becker_supermodular_not_sufficient_for_pam :
    ∃ (p : SearchParams) (f : Fin 4 → Fin 4 → ℝ) (ℓ W u : Fin 4 → ℝ),
      (∀ i j, f i j = f j i) ∧
      (∀ i j, 0 < f i j) ∧
      (∀ i j₁ j₂, j₁ < j₂ → f i j₁ < f i j₂) ∧
      StrictSupermodular f ∧
      HasIncreasingDifferences f ∧
      (∀ i, 0 < ℓ i) ∧
      (∀ i, 0 < u i) ∧
      SteadyStateEquilibrium p f Measure.count ℓ W u ∧
      HasDiagonal (matchingSet f W) ∧
      ¬ IsLatticePAM (matchingSet f W) ∧
      ¬ HasConvexSections (matchingSet f W) :=
  ⟨beckerParams, beckerF, beckerEll, beckerW, beckerU,
    beckerF_symm, beckerF_pos, beckerF_strictMono_right, beckerF_strictSupermodular,
    beckerF_supermodular, beckerEll_pos, beckerU_pos, becker_equilibrium,
    becker_diagonal_matching, becker_fails_lattice_pam, becker_fails_convex_sections⟩

end ShimerSmithAssortativeSearch
