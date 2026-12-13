/-
Copyright (c) 2026 Formalization of Shimer & Smith (2000). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Order.Monotone

/-!
# Shimer & Smith (2000): Search-Matching Primitives and Assortative Matching Geometry

This module formalizes the foundational primitives of the search-matching economy from
Shimer & Smith (2000), "Assortative Matching and Search" (Econometrica 68(2): 343–370),
including:
* Search parameters (`r`, `α`, `δ`, `κ = α / (2 * (r + δ))`), surplus `S`, matching set `M`,
  Bellman optimality equation, and steady-state flow-balance equation.
* Supermodularity (`HasIncreasingDifferences`), log-supermodularity (`LogSupermodular`),
  and log-submodularity (`LogSubmodular`), both globally and restricted to domains.
* Positive Assortative Matching (PAM) via the lattice property (`IsLatticePAM`),
  Negative Assortative Matching (NAM) (`IsAntiLatticeNAM`), and convex sections (`HasConvexSections`).
* Propositions 1, 2, and 3: diagonal matching from Bellman optimality + lattice PAM,
  geometric equivalence of lattice PAM with convex sections and nondecreasing matching bounds
  `a(x), b(x)`, and the dual characterization of NAM with antitone bounds.
-/

open MeasureTheory Set

namespace ShimerSmithAssortativeSearch

/-! ### Search-Matching Economy Primitives -/

/-- Parameters of a continuous-time search and matching economy:
discount rate `r > 0`, meeting rate `α > 0`, and exogenous separation rate `δ > 0`. -/
structure SearchParams where
  r : ℝ
  α : ℝ
  δ : ℝ
  hr : 0 < r
  hα : 0 < α
  hδ : 0 < δ

namespace SearchParams

/-- Effective search-surplus weight `κ = α / (2 * (r + δ))`. -/
noncomputable def kappa (p : SearchParams) : ℝ :=
  p.α / (2 * (p.r + p.δ))

theorem kappa_pos (p : SearchParams) : 0 < p.kappa := by
  unfold kappa
  exact div_pos p.hα (mul_pos two_pos (add_pos p.hr p.hδ))

end SearchParams

section EconomyDefs

variable {X Y : Type*}

/-- Match surplus `S(x, y) = f(x, y) - W(x) - W(y)`. -/
def surplus (f : X → X → ℝ) (W : X → ℝ) (x y : X) : ℝ :=
  f x y - W x - W y

/-- Mutual acceptance (matching) set `M = {(x, y) | S(x, y) ≥ 0}`. -/
def matchingSet (f : X → X → ℝ) (W : X → ℝ) : Set (X × X) :=
  { q | 0 ≤ surplus f W q.1 q.2 }

/-- The `x`-section `M(x) = {y | (x, y) ∈ M}` of a matching set `M`. -/
def matchingSection (M : Set (X × Y)) (x : X) : Set Y :=
  { y | (x, y) ∈ M }

@[simp]
theorem mem_matchingSection {M : Set (X × Y)} {x : X} {y : Y} :
    y ∈ matchingSection M x ↔ (x, y) ∈ M :=
  Iff.rfl

@[simp]
theorem mem_matchingSet {f : X → X → ℝ} {W : X → ℝ} {x y : X} :
    (x, y) ∈ matchingSet f W ↔ 0 ≤ surplus f W x y :=
  Iff.rfl

/-- Symmetry of a matching set `M`. -/
def IsSymmetricSet (M : Set (X × X)) : Prop :=
  ∀ ⦃x y : X⦄, (x, y) ∈ M → (y, x) ∈ M

theorem matchingSet_symmetric {f : X → X → ℝ} (hf_sym : ∀ x y, f x y = f y x)
    (W : X → ℝ) : IsSymmetricSet (matchingSet f W) := by
  intro x y hxy
  simp only [mem_matchingSet, surplus] at hxy ⊢
  rw [hf_sym y x]
  linarith

/-- Every type in `D` matches with itself. -/
def HasDiagonalOn (M : Set (X × X)) (D : Set X) : Prop :=
  ∀ ⦃x : X⦄, x ∈ D → (x, x) ∈ M

/-- Every type matches with itself. -/
def HasDiagonal (M : Set (X × X)) : Prop :=
  ∀ x : X, (x, x) ∈ M

/-- Bellman optimality equation for unmatched value `W` under matching measure `μ`:
`r * W x = κ * ∫ y in M(x), S x y ∂μ`. -/
def BellmanEq (p : SearchParams) (f : X → X → ℝ) [MeasurableSpace X]
    (μ : Measure X) (W : X → ℝ) : Prop :=
  ∀ x : X, p.r * W x =
    p.kappa * ∫ y in matchingSection (matchingSet f W) x, surplus f W x y ∂μ

/-- Bellman optimality restricted to a domain `D : Set X` (with integral over `M(x) ∩ D`). -/
def BellmanEqOn (p : SearchParams) (f : X → X → ℝ) [MeasurableSpace X]
    (μ : Measure X) (D : Set X) (W : X → ℝ) : Prop :=
  ∀ x ∈ D, p.r * W x =
    p.kappa * ∫ y in matchingSection (matchingSet f W) x ∩ D, surplus f W x y ∂μ

theorem bellmanEqOn_univ_iff (p : SearchParams) (f : X → X → ℝ) [MeasurableSpace X]
    (μ : Measure X) (W : X → ℝ) :
    BellmanEqOn p f μ Set.univ W ↔ BellmanEq p f μ W := by
  simp [BellmanEqOn, BellmanEq]

theorem bellmanEqOn_iff_restrict (p : SearchParams) (f : X → X → ℝ) [MeasurableSpace X]
    (μ : Measure X) {D : Set X} (hD : MeasurableSet D) (W : X → ℝ) :
    BellmanEqOn p f μ D W ↔
      ∀ x ∈ D, p.r * W x =
        p.kappa * ∫ y in matchingSection (matchingSet f W) x, surplus f W x y ∂(μ.restrict D) := by
  simp only [BellmanEqOn, Measure.restrict_restrict' hD]

/-- Steady-state flow-balance equation for unmatched distribution `u` given total density `ℓ`,
base measure `ν`, and matching set `M`:
`u x = (δ * ℓ x) / (δ + α * ∫ y in M(x), u y ∂ν)`. -/
def FlowBalanceEq (p : SearchParams) [MeasurableSpace X] (ν : Measure X)
    (ℓ : X → ℝ) (M : Set (X × X)) (u : X → ℝ) : Prop :=
  ∀ x : X, u x = (p.δ * ℓ x) / (p.δ + p.α * ∫ y in matchingSection M x, u y ∂ν)

/-- Steady-state flow-balance equation restricted to `D : Set X`. -/
def FlowBalanceEqOn (p : SearchParams) [MeasurableSpace X] (ν : Measure X)
    (ℓ : X → ℝ) (M : Set (X × X)) (D : Set X) (u : X → ℝ) : Prop :=
  ∀ x ∈ D, u x = (p.δ * ℓ x) / (p.δ + p.α * ∫ y in matchingSection M x ∩ D, u y ∂ν)

/-- Coupled steady-state search equilibrium `(W, u)` for economy `(p, f, ν, ℓ)`:
`u ≥ 0` solves flow balance for `M = matchingSet f W`, and `W` solves the Bellman
equation with respect to the unmatched measure `μ = ν.withDensity (ENNReal.ofReal ∘ u)`. -/
def SteadyStateEquilibrium (p : SearchParams) (f : X → X → ℝ) [MeasurableSpace X]
    (ν : Measure X) (ℓ : X → ℝ) (W u : X → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧
    BellmanEq p f (ν.withDensity (fun y => ENNReal.ofReal (u y))) W ∧
    FlowBalanceEq p ν ℓ (matchingSet f W) u

/-- Coupled steady-state search equilibrium restricted to domain `D : Set X`. -/
def SteadyStateEquilibriumOn (p : SearchParams) (f : X → X → ℝ) [MeasurableSpace X]
    (ν : Measure X) (ℓ : X → ℝ) (D : Set X) (W u : X → ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ u x) ∧
    BellmanEqOn p f ((ν.restrict D).withDensity (fun y => ENNReal.ofReal (u y))) D W ∧
    FlowBalanceEqOn p ν ℓ (matchingSet f W) D u

end EconomyDefs

/-! ### Supermodularity, Log-Supermodularity, and Log-Submodularity -/

section ModularityDefs

variable {α β : Type*} [Preorder α] [Preorder β]

/-- Supermodularity (increasing differences): `f(x₁, y₂) + f(x₂, y₁) ≤ f(x₁, y₁) + f(x₂, y₂)`
for `x₁ ≤ x₂` and `y₁ ≤ y₂`. -/
def HasIncreasingDifferences (f : α → β → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
    f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂

/-- Supermodularity restricted to `A × B`. -/
def HasIncreasingDifferencesOn (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ ≤ x₂ →
    ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ ≤ y₂ →
      f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂

/-- Strict supermodularity: `f(x₁, y₂) + f(x₂, y₁) < f(x₁, y₁) + f(x₂, y₂)`
for `x₁ < x₂` and `y₁ < y₂`. -/
def StrictSupermodular (f : α → β → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ →
    f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂

/-- Strict supermodularity restricted to `A × B`. -/
def StrictSupermodularOn (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ < x₂ →
    ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ < y₂ →
      f x₁ y₂ + f x₂ y₁ < f x₁ y₁ + f x₂ y₂

/-- Strict submodularity: `f(x₁, y₁) + f(x₂, y₂) < f(x₁, y₂) + f(x₂, y₁)`
for `x₁ < x₂` and `y₁ < y₂`. -/
def StrictSubmodular (f : α → β → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ →
    f x₁ y₁ + f x₂ y₂ < f x₁ y₂ + f x₂ y₁

/-- Log-supermodularity (`MTP₂`): `f ≥ 0` and `f(x₁, y₂) * f(x₂, y₁) ≤ f(x₁, y₁) * f(x₂, y₂)`
for `x₁ ≤ x₂` and `y₁ ≤ y₂`. -/
def LogSupermodular (f : α → β → ℝ) : Prop :=
  (∀ x y, 0 ≤ f x y) ∧
    ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      f x₁ y₂ * f x₂ y₁ ≤ f x₁ y₁ * f x₂ y₂

/-- Log-supermodularity restricted to `A × B`. -/
def LogSupermodularOn (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  (∀ x ∈ A, ∀ y ∈ B, 0 ≤ f x y) ∧
    ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ ≤ x₂ →
      ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ ≤ y₂ →
        f x₁ y₂ * f x₂ y₁ ≤ f x₁ y₁ * f x₂ y₂

/-- Strict log-supermodularity: `f ≥ 0` and strict inequality for `x₁ < x₂, y₁ < y₂`. -/
def StrictLogSupermodular (f : α → β → ℝ) : Prop :=
  (∀ x y, 0 ≤ f x y) ∧
    ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ < x₂ → y₁ < y₂ →
      f x₁ y₂ * f x₂ y₁ < f x₁ y₁ * f x₂ y₂

/-- Strict log-supermodularity restricted to `A × B`. -/
def StrictLogSupermodularOn (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  (∀ x ∈ A, ∀ y ∈ B, 0 ≤ f x y) ∧
    ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ < x₂ →
      ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ < y₂ →
        f x₁ y₂ * f x₂ y₁ < f x₁ y₁ * f x₂ y₂

/-- Log-submodularity: `f ≥ 0` and `f(x₁, y₁) * f(x₂, y₂) ≤ f(x₁, y₂) * f(x₂, y₁)`
for `x₁ ≤ x₂` and `y₁ ≤ y₂`. -/
def LogSubmodular (f : α → β → ℝ) : Prop :=
  (∀ x y, 0 ≤ f x y) ∧
    ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      f x₁ y₁ * f x₂ y₂ ≤ f x₁ y₂ * f x₂ y₁

/-- Log-submodularity restricted to `A × B`. -/
def LogSubmodularOn (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  (∀ x ∈ A, ∀ y ∈ B, 0 ≤ f x y) ∧
    ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ ≤ x₂ →
      ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ ≤ y₂ →
        f x₁ y₁ * f x₂ y₂ ≤ f x₁ y₂ * f x₂ y₁

/-- Strict log-submodularity restricted to `A × B`. -/
def StrictLogSubmodularOn (f : α → β → ℝ) (A : Set α) (B : Set β) : Prop :=
  (∀ x ∈ A, ∀ y ∈ B, 0 ≤ f x y) ∧
    ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ < x₂ →
      ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ < y₂ →
        f x₁ y₁ * f x₂ y₂ < f x₁ y₂ * f x₂ y₁

theorem logSupermodularOn_univ_iff (f : α → β → ℝ) :
    LogSupermodularOn f Set.univ Set.univ ↔ LogSupermodular f := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun x y => h0 x trivial y trivial, fun x₁ x₂ y₁ y₂ hx hy => h1 trivial trivial hx trivial trivial hy⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun x _ y _ => h0 x y, fun x₁ x₂ _ _ hx y₁ y₂ _ _ hy => h1 hx hy⟩

theorem logSubmodularOn_univ_iff (f : α → β → ℝ) :
    LogSubmodularOn f Set.univ Set.univ ↔ LogSubmodular f := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun x y => h0 x trivial y trivial, fun x₁ x₂ y₁ y₂ hx hy => h1 trivial trivial hx trivial trivial hy⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun x _ y _ => h0 x y, fun x₁ x₂ _ _ hx y₁ y₂ _ _ hy => h1 hx hy⟩

theorem strictSupermodular_imp_hasIncreasingDifferences {α β : Type*} [PartialOrder α]
    [PartialOrder β] {f : α → β → ℝ} (hf : StrictSupermodular f) :
    HasIncreasingDifferences f := by
  intro x₁ x₂ y₁ y₂ hx hy
  rcases eq_or_lt_of_le hx with rfl | hxlt
  · simp [add_comm]
  rcases eq_or_lt_of_le hy with rfl | hylt
  · simp
  exact (hf hxlt hylt).le

end ModularityDefs

/-! ### Assortative Matching Definitions (PAM, NAM, Convex Sections) -/

section AssortativeDefs

variable {α β : Type*}

/-- Positive Assortative Matching (lattice property of matching set `M`):
whenever `x₁ ≤ x₂` and `y₁ ≤ y₂`, if `(x₁, y₂) ∈ M` and `(x₂, y₁) ∈ M`,
then `(x₁, y₁) ∈ M` and `(x₂, y₂) ∈ M`. -/
def IsLatticePAM [Preorder α] [Preorder β] (M : Set (α × β)) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
    (x₁, y₂) ∈ M → (x₂, y₁) ∈ M → (x₁, y₁) ∈ M ∧ (x₂, y₂) ∈ M

/-- Lattice PAM restricted to `A × B`. -/
def IsLatticePAMOn [Preorder α] [Preorder β] (M : Set (α × β)) (A : Set α) (B : Set β) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ ≤ x₂ →
    ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ ≤ y₂ →
      (x₁, y₂) ∈ M → (x₂, y₁) ∈ M → (x₁, y₁) ∈ M ∧ (x₂, y₂) ∈ M

/-- Negative Assortative Matching (anti-lattice property of matching set `M`):
whenever `x₁ ≤ x₂` and `y₁ ≤ y₂`, if `(x₁, y₁) ∈ M` and `(x₂, y₂) ∈ M`,
then `(x₁, y₂) ∈ M` and `(x₂, y₁) ∈ M`. -/
def IsAntiLatticeNAM [Preorder α] [Preorder β] (M : Set (α × β)) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄ ⦃y₁ y₂ : β⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
    (x₁, y₁) ∈ M → (x₂, y₂) ∈ M → (x₁, y₂) ∈ M ∧ (x₂, y₁) ∈ M

/-- Anti-lattice NAM restricted to `A × B`. -/
def IsAntiLatticeNAMOn [Preorder α] [Preorder β] (M : Set (α × β)) (A : Set α) (B : Set β) : Prop :=
  ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ A → x₂ ∈ A → x₁ ≤ x₂ →
    ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ B → y₂ ∈ B → y₁ ≤ y₂ →
      (x₁, y₁) ∈ M → (x₂, y₂) ∈ M → (x₁, y₂) ∈ M ∧ (x₂, y₁) ∈ M

/-- Every section `M(x)` is order-convex (`OrdConnected`). -/
def HasConvexSections [Preorder β] (M : Set (α × β)) : Prop :=
  ∀ x : α, (matchingSection M x).OrdConnected

/-- Every section `M(x) ∩ B` is order-convex for `x ∈ A`. -/
def HasConvexSectionsOn [Preorder β] (M : Set (α × β)) (A : Set α) (B : Set β) : Prop :=
  ∀ x ∈ A, (matchingSection M x ∩ B).OrdConnected

/-- Equivalence between `IsLatticePAM` and the sublattice closure property on linear orders. -/
theorem isLatticePAM_iff_sublattice [LinearOrder α] [LinearOrder β] (M : Set (α × β)) :
    IsLatticePAM M ↔
      ∀ ⦃a₁ b₁ a₂ b₂⦄, (a₁, b₁) ∈ M → (a₂, b₂) ∈ M →
        (min a₁ a₂, min b₁ b₂) ∈ M ∧ (max a₁ a₂, max b₁ b₂) ∈ M := by
  constructor
  · intro hM a₁ b₁ a₂ b₂ h₁ h₂
    rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
    · simp only [min_eq_left ha, min_eq_left hb, max_eq_right ha, max_eq_right hb]
      exact ⟨h₁, h₂⟩
    · simp only [min_eq_left ha, min_eq_right hb, max_eq_right ha, max_eq_left hb]
      exact hM ha hb h₁ h₂
    · simp only [min_eq_right ha, min_eq_left hb, max_eq_left ha, max_eq_right hb]
      exact ⟨(hM ha hb h₂ h₁).1, (hM ha hb h₂ h₁).2⟩
    · simp only [min_eq_right ha, min_eq_right hb, max_eq_left ha, max_eq_left hb]
      exact ⟨h₂, h₁⟩
  · intro hsub x₁ x₂ y₁ y₂ hx hy h₁₂ h₂₁
    have h := hsub h₁₂ h₂₁
    rwa [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy] at h

end AssortativeDefs

/-! ### Propositions 1, 2, and 3 (Geometry of Matching Sets) -/

section Propositions

/-- **Proposition 1 (Diagonal Matching from Lattice PAM & Bellman Optimality)**:
In any symmetric Bellman equilibrium with `0 ≤ f x x`, if the matching set satisfies the
lattice property `IsLatticePAM`, then every type matches with itself (`(x, x) ∈ M`). -/
theorem equilibrium_self_matching_of_lattice {X : Type*} [LinearOrder X] [MeasurableSpace X]
    {p : SearchParams} {f : X → X → ℝ} {μ : Measure X} {W : X → ℝ}
    (hBell : BellmanEq p f μ W) (hsym : IsSymmetricSet (matchingSet f W))
    (hpam : IsLatticePAM (matchingSet f W)) (hf_nonneg : ∀ x, 0 ≤ f x x) :
    HasDiagonal (matchingSet f W) := by
  intro x
  by_cases hne : (matchingSection (matchingSet f W) x).Nonempty
  · obtain ⟨y, hy⟩ := hne
    have hyx : (y, x) ∈ matchingSet f W := hsym hy
    have hsub := (isLatticePAM_iff_sublattice (matchingSet f W)).mp hpam hy hyx
    rcases le_total x y with hxy | hyx_le
    · simpa [min_eq_left hxy, min_eq_right hxy] using hsub.1
    · simpa [max_eq_left hyx_le, max_eq_right hyx_le] using hsub.2
  · have hempty : matchingSection (matchingSet f W) x = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hW := hBell x
    rw [hempty, Measure.restrict_empty, integral_zero_measure, mul_zero] at hW
    have hWx0 : W x = 0 := (mul_eq_zero.mp hW).resolve_left p.hr.ne'
    simp only [mem_matchingSet, surplus, hWx0, sub_zero]
    exact hf_nonneg x

/-- Restricted-domain version of Proposition 1. -/
theorem equilibrium_self_matching_of_latticeOn {X : Type*} [LinearOrder X] [MeasurableSpace X]
    {p : SearchParams} {f : X → X → ℝ} {μ : Measure X} {D : Set X} {W : X → ℝ}
    (hBell : BellmanEqOn p f μ D W) (hsym : IsSymmetricSet (matchingSet f W))
    (hpam : IsLatticePAMOn (matchingSet f W) D D) (hf_nonneg : ∀ x ∈ D, 0 ≤ f x x) :
    HasDiagonalOn (matchingSet f W) D := by
  intro x hx
  by_cases hne : (matchingSection (matchingSet f W) x ∩ D).Nonempty
  · obtain ⟨y, hyM, hyD⟩ := hne
    have hyx : (y, x) ∈ matchingSet f W := hsym hyM
    rcases le_total x y with hxy | hyx_le
    · exact (hpam hx hyD hxy hx hyD hxy hyM hyx).1
    · exact (hpam hyD hx hyx_le hyD hx hyx_le hyx hyM).2
  · have hempty : matchingSection (matchingSet f W) x ∩ D = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hW := hBell x hx
    rw [hempty, Measure.restrict_empty, integral_zero_measure, mul_zero] at hW
    have hWx0 : W x = 0 := (mul_eq_zero.mp hW).resolve_left p.hr.ne'
    simp only [mem_matchingSet, surplus, hWx0, sub_zero]
    exact hf_nonneg x hx

/-- **Proposition 2 (Shimer & Smith 2000)**:
If `M` satisfies the lattice PAM property and contains the diagonal `(y, y) ∈ M`,
then every matching section `M(x)` is order-convex (`HasConvexSections M`). -/
theorem lattice_implies_convex_sections {X : Type*} [LinearOrder X] {M : Set (X × X)}
    (hpam : IsLatticePAM M) (hdiag : HasDiagonal M) : HasConvexSections M := by
  intro x
  rw [Set.ordConnected_iff]
  intro y₁ hy₁ y₂ hy₂ hy₁₂ y hy
  rcases le_total x y with hxy | hyx
  · exact (hpam hxy hy.2 hy₂ (hdiag y)).1
  · exact (hpam hyx hy.1 (hdiag y) hy₁).2

/-- Restricted-domain version of Proposition 2 (when `D` is order-convex, e.g. an interval). -/
theorem lattice_implies_convex_sectionsOn {X : Type*} [LinearOrder X] {M : Set (X × X)}
    {D : Set X} (hD : D.OrdConnected) (hpam : IsLatticePAMOn M D D) (hdiag : HasDiagonalOn M D) :
    HasConvexSectionsOn M D D := by
  intro x hx
  rw [Set.ordConnected_iff]
  rintro y₁ ⟨hy₁M, hy₁D⟩ y₂ ⟨hy₂M, hy₂D⟩ hy₁₂ y ⟨hy₁y, hyy₂⟩
  have hyD : y ∈ D := hD.out hy₁D hy₂D ⟨hy₁y, hyy₂⟩
  refine ⟨?_, hyD⟩
  rcases le_total x y with hxy | hyx
  · exact (hpam hx hyD hxy hyD hy₂D hyy₂ hy₂M (hdiag hyD)).1
  · exact (hpam hyD hx hyx hy₁D hyD hy₁y (hdiag hyD) hy₁M).2

/-- Combined Proposition 1 + Proposition 2 for a symmetric Bellman equilibrium:
lattice PAM implies convex sections. -/
theorem equilibrium_lattice_implies_convex_sections {X : Type*} [LinearOrder X]
    [MeasurableSpace X] {p : SearchParams} {f : X → X → ℝ} {μ : Measure X} {W : X → ℝ}
    (hBell : BellmanEq p f μ W) (hsym : IsSymmetricSet (matchingSet f W))
    (hpam : IsLatticePAM (matchingSet f W)) (hf_nonneg : ∀ x, 0 ≤ f x x) :
    HasConvexSections (matchingSet f W) :=
  lattice_implies_convex_sections hpam
    (equilibrium_self_matching_of_lattice hBell hsym hpam hf_nonneg)

/-- Converse geometric bridge used in Theorem 2 (PAM):
if `M` is symmetric, has convex sections, and contains the diagonal, then `M` satisfies `IsLatticePAM`. -/
theorem symmetric_convex_diagonal_implies_pam {X : Type*} [LinearOrder X] {M : Set (X × X)}
    (hsym : IsSymmetricSet M) (hconv : HasConvexSections M) (hdiag : HasDiagonal M) :
    IsLatticePAM M := by
  intro x₁ x₂ y₁ y₂ hx hy h₁₂ h₂₁
  constructor
  · rcases le_total x₁ y₁ with hxy | hyx
    · exact (hconv x₁).out (hdiag x₁) h₁₂ ⟨hxy, hy⟩
    · exact hsym ((hconv y₁).out (hdiag y₁) (hsym h₂₁) ⟨hyx, hx⟩)
  · rcases le_total y₂ x₂ with hyx | hxy
    · exact (hconv x₂).out h₂₁ (hdiag x₂) ⟨hy, hyx⟩
    · exact hsym ((hconv y₂).out (hsym h₁₂) (hdiag y₂) ⟨hx, hxy⟩)

/-- Restricted-domain version of `symmetric_convex_diagonal_implies_pam`. -/
theorem symmetric_convex_diagonal_implies_pamOn {X : Type*} [LinearOrder X] {M : Set (X × X)}
    {D : Set X} (hsym : IsSymmetricSet M) (hconv : HasConvexSectionsOn M D D)
    (hdiag : HasDiagonalOn M D) :
    IsLatticePAMOn M D D := by
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy h₁₂ h₂₁
  constructor
  · rcases le_total x₁ y₁ with hxy | hyx
    · exact ((hconv x₁ hx₁).out ⟨hdiag hx₁, hx₁⟩ ⟨h₁₂, hy₂⟩ ⟨hxy, hy⟩).1
    · exact hsym ((hconv y₁ hy₁).out ⟨hdiag hy₁, hy₁⟩ ⟨hsym h₂₁, hx₂⟩ ⟨hyx, hx⟩).1
  · rcases le_total y₂ x₂ with hyx | hxy
    · exact ((hconv x₂ hx₂).out ⟨h₂₁, hy₁⟩ ⟨hdiag hx₂, hx₂⟩ ⟨hy, hyx⟩).1
    · exact hsym ((hconv y₂ hy₂).out ⟨hsym h₁₂, hx₁⟩ ⟨hdiag hy₂, hy₂⟩ ⟨hx, hxy⟩).1

/-- **Proposition 3 (Interval-section form for PAM)**:
If every section `M(x)` equals a nonempty closed interval `[a(x), b(x)]`, then
`IsLatticePAM M` holds if and only if both bounds `a` and `b` are nondecreasing. -/
theorem pam_iff_monotone_bounds_of_Icc {X : Type*} [LinearOrder X] {M : Set (X × X)}
    {a b : X → X} (hsec : ∀ x, matchingSection M x = Set.Icc (a x) (b x))
    (hle : ∀ x, a x ≤ b x) :
    IsLatticePAM M ↔ Monotone a ∧ Monotone b := by
  constructor
  · intro hpam
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, a x₁) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨le_rfl, hle x₁⟩
      have h2 : (x₂, a x₂) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨le_rfl, hle x₂⟩
      have h12 : (x₁, a x₂) ∈ M := (hpam hx hlt.le h1 h2).1
      rw [← mem_matchingSection, hsec] at h12
      exact absurd h12.1 (not_le_of_gt hlt)
    · intro x₁ x₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, b x₁) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨hle x₁, le_rfl⟩
      have h2 : (x₂, b x₂) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨hle x₂, le_rfl⟩
      have h21 : (x₂, b x₁) ∈ M := (hpam hx hlt.le h1 h2).2
      rw [← mem_matchingSection, hsec] at h21
      exact absurd h21.2 (not_le_of_gt hlt)
  · rintro ⟨ha, hb⟩ x₁ x₂ y₁ y₂ hx hy h₁₂ h₂₁
    rw [← mem_matchingSection, hsec] at h₁₂ h₂₁
    constructor
    · rw [← mem_matchingSection, hsec]
      exact ⟨(ha hx).trans h₂₁.1, hy.trans h₁₂.2⟩
    · rw [← mem_matchingSection, hsec]
      exact ⟨h₂₁.1.trans hy, h₁₂.2.trans (hb hx)⟩

/-- **Proposition 3 (Full geometric equivalence on `ℝ`)**:
Suppose every matching section `M(x)` is closed, bounded, and nonempty, and let
`a(x) = inf M(x)` and `b(x) = sup M(x)`. Then `M` has the lattice PAM property and convex
sections if and only if `M` has convex sections and `a`, `b` are both nondecreasing. -/
theorem pam_iff_monotone_bounds {M : Set (ℝ × ℝ)}
    (hclosed : ∀ x, IsClosed (matchingSection M x))
    (hbdd_below : ∀ x, BddBelow (matchingSection M x))
    (hbdd_above : ∀ x, BddAbove (matchingSection M x))
    (hne : ∀ x, (matchingSection M x).Nonempty) :
    (IsLatticePAM M ∧ HasConvexSections M) ↔
      HasConvexSections M ∧
        Monotone (fun x => sInf (matchingSection M x)) ∧
        Monotone (fun x => sSup (matchingSection M x)) := by
  set a : ℝ → ℝ := fun x => sInf (matchingSection M x)
  set b : ℝ → ℝ := fun x => sSup (matchingSection M x)
  have hmem_a : ∀ x, a x ∈ matchingSection M x := fun x =>
    (hclosed x).csInf_mem (hne x) (hbdd_below x)
  have hmem_b : ∀ x, b x ∈ matchingSection M x := fun x =>
    (hclosed x).csSup_mem (hne x) (hbdd_above x)
  have hle : ∀ x, a x ≤ b x := fun x => le_csSup (hbdd_above x) (hmem_a x)
  have hiff_sec : HasConvexSections M → ∀ x, matchingSection M x = Set.Icc (a x) (b x) := by
    intro hconv x
    ext y
    constructor
    · intro hy
      exact ⟨csInf_le (hbdd_below x) hy, le_csSup (hbdd_above x) hy⟩
    · intro hy
      exact (hconv x).out (hmem_a x) (hmem_b x) hy
  constructor
  · rintro ⟨hpam, hconv⟩
    refine ⟨hconv, ?_⟩
    exact (pam_iff_monotone_bounds_of_Icc (hiff_sec hconv) hle).mp hpam
  · rintro ⟨hconv, ha, hb⟩
    refine ⟨?_, hconv⟩
    exact (pam_iff_monotone_bounds_of_Icc (hiff_sec hconv) hle).mpr ⟨ha, hb⟩

/-- **Propositions 2 & 3 Combined (under diagonal matching on `ℝ`)**:
If `M` has closed bounded nonempty sections and contains the diagonal `(x, x) ∈ M`,
then `IsLatticePAM M` is equivalent to convex sections with nondecreasing bounds `a(x), b(x)`. -/
theorem pam_iff_convex_and_monotone_bounds_of_diag {M : Set (ℝ × ℝ)}
    (hdiag : HasDiagonal M)
    (hclosed : ∀ x, IsClosed (matchingSection M x))
    (hbdd_below : ∀ x, BddBelow (matchingSection M x))
    (hbdd_above : ∀ x, BddAbove (matchingSection M x))
    (hne : ∀ x, (matchingSection M x).Nonempty) :
    IsLatticePAM M ↔
      HasConvexSections M ∧
        Monotone (fun x => sInf (matchingSection M x)) ∧
        Monotone (fun x => sSup (matchingSection M x)) := by
  have h := pam_iff_monotone_bounds hclosed hbdd_below hbdd_above hne
  exact ⟨fun hpam => h.mp ⟨hpam, lattice_implies_convex_sections hpam hdiag⟩,
    fun hr => (h.mpr hr).1⟩

/-- Restricted-domain `Icc` characterization for PAM on `D`. -/
theorem pam_iff_monotone_boundsOn_of_Icc {X : Type*} [LinearOrder X] {M : Set (X × X)}
    {D : Set X} {a b : X → X}
    (hsec : ∀ x ∈ D, matchingSection M x ∩ D = Set.Icc (a x) (b x))
    (hle : ∀ x ∈ D, a x ≤ b x)
    (haD : ∀ x ∈ D, a x ∈ D) (hbD : ∀ x ∈ D, b x ∈ D) :
    IsLatticePAMOn M D D ↔ MonotoneOn a D ∧ MonotoneOn b D := by
  have mem_sec : ∀ {x y : X}, x ∈ D → (y ∈ Set.Icc (a x) (b x) ↔ (x, y) ∈ M ∧ y ∈ D) := by
    intro x y hx
    rw [← hsec x hx]
    rfl
  constructor
  · intro hpam
    refine ⟨?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, a x₁) ∈ M := ((mem_sec hx₁).mp ⟨le_rfl, hle x₁ hx₁⟩).1
      have h2 : (x₂, a x₂) ∈ M := ((mem_sec hx₂).mp ⟨le_rfl, hle x₂ hx₂⟩).1
      have h12 : (x₁, a x₂) ∈ M := (hpam hx₁ hx₂ hx (haD x₂ hx₂) (haD x₁ hx₁) hlt.le h1 h2).1
      have hmem : a x₂ ∈ Set.Icc (a x₁) (b x₁) := (mem_sec hx₁).mpr ⟨h12, haD x₂ hx₂⟩
      exact absurd hmem.1 (not_le_of_gt hlt)
    · intro x₁ hx₁ x₂ hx₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, b x₁) ∈ M := ((mem_sec hx₁).mp ⟨hle x₁ hx₁, le_rfl⟩).1
      have h2 : (x₂, b x₂) ∈ M := ((mem_sec hx₂).mp ⟨hle x₂ hx₂, le_rfl⟩).1
      have h21 : (x₂, b x₁) ∈ M := (hpam hx₁ hx₂ hx (hbD x₂ hx₂) (hbD x₁ hx₁) hlt.le h1 h2).2
      have hmem : b x₁ ∈ Set.Icc (a x₂) (b x₂) := (mem_sec hx₂).mpr ⟨h21, hbD x₁ hx₁⟩
      exact absurd hmem.2 (not_le_of_gt hlt)
  · rintro ⟨ha, hb⟩ x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy h₁₂ h₂₁
    have h₁₂' : y₂ ∈ Set.Icc (a x₁) (b x₁) := (mem_sec hx₁).mpr ⟨h₁₂, hy₂⟩
    have h₂₁' : y₁ ∈ Set.Icc (a x₂) (b x₂) := (mem_sec hx₂).mpr ⟨h₂₁, hy₁⟩
    constructor
    · exact ((mem_sec hx₁).mp ⟨(ha hx₁ hx₂ hx).trans h₂₁'.1, hy.trans h₁₂'.2⟩).1
    · exact ((mem_sec hx₂).mp ⟨h₂₁'.1.trans hy, h₁₂'.2.trans (hb hx₁ hx₂ hx)⟩).1

/-- Interval-section characterization for Negative Assortative Matching (NAM). -/
theorem nam_iff_antitone_bounds_of_Icc {X : Type*} [LinearOrder X] {M : Set (X × X)}
    {a b : X → X} (hsec : ∀ x, matchingSection M x = Set.Icc (a x) (b x))
    (hle : ∀ x, a x ≤ b x) :
    IsAntiLatticeNAM M ↔ Antitone a ∧ Antitone b := by
  constructor
  · intro hnam
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, a x₁) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨le_rfl, hle x₁⟩
      have h2 : (x₂, a x₂) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨le_rfl, hle x₂⟩
      have h21 : (x₂, a x₁) ∈ M := (hnam hx hlt.le h1 h2).2
      rw [← mem_matchingSection, hsec] at h21
      exact absurd h21.1 (not_le_of_gt hlt)
    · intro x₁ x₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, b x₁) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨hle x₁, le_rfl⟩
      have h2 : (x₂, b x₂) ∈ M := by rw [← mem_matchingSection, hsec]; exact ⟨hle x₂, le_rfl⟩
      have h12 : (x₁, b x₂) ∈ M := (hnam hx hlt.le h1 h2).1
      rw [← mem_matchingSection, hsec] at h12
      exact absurd h12.2 (not_le_of_gt hlt)
  · rintro ⟨ha, hb⟩ x₁ x₂ y₁ y₂ hx hy h₁₁ h₂₂
    rw [← mem_matchingSection, hsec] at h₁₁ h₂₂
    constructor
    · rw [← mem_matchingSection, hsec]
      exact ⟨h₁₁.1.trans hy, h₂₂.2.trans (hb hx)⟩
    · rw [← mem_matchingSection, hsec]
      exact ⟨(ha hx).trans h₁₁.1, hy.trans h₂₂.2⟩

/-- Full geometric characterization of NAM on `ℝ`. -/
theorem nam_iff_antitone_bounds {M : Set (ℝ × ℝ)}
    (hclosed : ∀ x, IsClosed (matchingSection M x))
    (hbdd_below : ∀ x, BddBelow (matchingSection M x))
    (hbdd_above : ∀ x, BddAbove (matchingSection M x))
    (hne : ∀ x, (matchingSection M x).Nonempty) :
    (IsAntiLatticeNAM M ∧ HasConvexSections M) ↔
      HasConvexSections M ∧
        Antitone (fun x => sInf (matchingSection M x)) ∧
        Antitone (fun x => sSup (matchingSection M x)) := by
  set a : ℝ → ℝ := fun x => sInf (matchingSection M x)
  set b : ℝ → ℝ := fun x => sSup (matchingSection M x)
  have hmem_a : ∀ x, a x ∈ matchingSection M x := fun x =>
    (hclosed x).csInf_mem (hne x) (hbdd_below x)
  have hmem_b : ∀ x, b x ∈ matchingSection M x := fun x =>
    (hclosed x).csSup_mem (hne x) (hbdd_above x)
  have hle : ∀ x, a x ≤ b x := fun x => le_csSup (hbdd_above x) (hmem_a x)
  have hiff_sec : HasConvexSections M → ∀ x, matchingSection M x = Set.Icc (a x) (b x) := by
    intro hconv x
    ext y
    constructor
    · intro hy
      exact ⟨csInf_le (hbdd_below x) hy, le_csSup (hbdd_above x) hy⟩
    · intro hy
      exact (hconv x).out (hmem_a x) (hmem_b x) hy
  constructor
  · rintro ⟨hnam, hconv⟩
    exact ⟨hconv, (nam_iff_antitone_bounds_of_Icc (hiff_sec hconv) hle).mp hnam⟩
  · rintro ⟨hconv, ha, hb⟩
    exact ⟨(nam_iff_antitone_bounds_of_Icc (hiff_sec hconv) hle).mpr ⟨ha, hb⟩, hconv⟩

/-- Restricted-domain `Icc` characterization for NAM on `D`. -/
theorem nam_iff_antitone_boundsOn_of_Icc {X : Type*} [LinearOrder X] {M : Set (X × X)}
    {D : Set X} {a b : X → X}
    (hsec : ∀ x ∈ D, matchingSection M x ∩ D = Set.Icc (a x) (b x))
    (hle : ∀ x ∈ D, a x ≤ b x)
    (haD : ∀ x ∈ D, a x ∈ D) (hbD : ∀ x ∈ D, b x ∈ D) :
    IsAntiLatticeNAMOn M D D ↔ AntitoneOn a D ∧ AntitoneOn b D := by
  have mem_sec : ∀ {x y : X}, x ∈ D → (y ∈ Set.Icc (a x) (b x) ↔ (x, y) ∈ M ∧ y ∈ D) := by
    intro x y hx
    rw [← hsec x hx]
    rfl
  constructor
  · intro hnam
    refine ⟨?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, a x₁) ∈ M := ((mem_sec hx₁).mp ⟨le_rfl, hle x₁ hx₁⟩).1
      have h2 : (x₂, a x₂) ∈ M := ((mem_sec hx₂).mp ⟨le_rfl, hle x₂ hx₂⟩).1
      have h21 : (x₂, a x₁) ∈ M := (hnam hx₁ hx₂ hx (haD x₁ hx₁) (haD x₂ hx₂) hlt.le h1 h2).2
      have hmem : a x₁ ∈ Set.Icc (a x₂) (b x₂) := (mem_sec hx₂).mpr ⟨h21, haD x₁ hx₁⟩
      exact absurd hmem.1 (not_le_of_gt hlt)
    · intro x₁ hx₁ x₂ hx₂ hx
      by_contra hlt
      push Not at hlt
      have h1 : (x₁, b x₁) ∈ M := ((mem_sec hx₁).mp ⟨hle x₁ hx₁, le_rfl⟩).1
      have h2 : (x₂, b x₂) ∈ M := ((mem_sec hx₂).mp ⟨hle x₂ hx₂, le_rfl⟩).1
      have h12 : (x₁, b x₂) ∈ M := (hnam hx₁ hx₂ hx (hbD x₁ hx₁) (hbD x₂ hx₂) hlt.le h1 h2).1
      have hmem : b x₂ ∈ Set.Icc (a x₁) (b x₁) := (mem_sec hx₁).mpr ⟨h12, hbD x₂ hx₂⟩
      exact absurd hmem.2 (not_le_of_gt hlt)
  · rintro ⟨ha, hb⟩ x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy h₁₁ h₂₂
    have h₁₁' : y₁ ∈ Set.Icc (a x₁) (b x₁) := (mem_sec hx₁).mpr ⟨h₁₁, hy₁⟩
    have h₂₂' : y₂ ∈ Set.Icc (a x₂) (b x₂) := (mem_sec hx₂).mpr ⟨h₂₂, hy₂⟩
    constructor
    · exact ((mem_sec hx₁).mp ⟨h₁₁'.1.trans hy, h₂₂'.2.trans (hb hx₁ hx₂ hx)⟩).1
    · exact ((mem_sec hx₂).mp ⟨(ha hx₁ hx₂ hx).trans h₁₁'.1, hy.trans h₂₂'.2⟩).1

/-- Symmetry + closed convex sections + antitone lower bound `a` implies antitone upper
bound `b` and full `IsAntiLatticeNAMOn` on `D`. -/
theorem symmetric_convex_antitone_lower_implies_namOn {X : Type*} [LinearOrder X]
    {M : Set (X × X)} {D : Set X} {a b : X → X}
    (hsym : IsSymmetricSet M)
    (hsec : ∀ x ∈ D, matchingSection M x ∩ D = Set.Icc (a x) (b x))
    (hle : ∀ x ∈ D, a x ≤ b x)
    (haD : ∀ x ∈ D, a x ∈ D) (hbD : ∀ x ∈ D, b x ∈ D)
    (ha_anti : AntitoneOn a D) :
    AntitoneOn b D ∧ IsAntiLatticeNAMOn M D D := by
  have mem_sec : ∀ {x y : X}, x ∈ D → (y ∈ Set.Icc (a x) (b x) ↔ (x, y) ∈ M ∧ y ∈ D) := by
    intro x y hx
    rw [← hsec x hx]
    rfl
  have hb_anti : AntitoneOn b D := by
    intro x₁ hx₁ x₂ hx₂ hx
    by_contra hlt
    push Not at hlt
    set y₁ := b x₁
    set y₂ := b x₂
    have hy₁D : y₁ ∈ D := hbD x₁ hx₁
    have hy₂D : y₂ ∈ D := hbD x₂ hx₂
    have h1 : (y₁, x₁) ∈ M := hsym ((mem_sec hx₁).mp ⟨hle x₁ hx₁, le_rfl⟩).1
    have h2 : (y₂, x₂) ∈ M := hsym ((mem_sec hx₂).mp ⟨hle x₂ hx₂, le_rfl⟩).1
    have h1_sec : x₁ ∈ Set.Icc (a y₁) (b y₁) := (mem_sec hy₁D).mpr ⟨h1, hx₁⟩
    have h2_sec : x₂ ∈ Set.Icc (a y₂) (b y₂) := (mem_sec hy₂D).mpr ⟨h2, hx₂⟩
    have hnot : (x₁, y₂) ∉ M := by
      intro hm
      have hmem : y₂ ∈ Set.Icc (a x₁) (b x₁) := (mem_sec hx₁).mpr ⟨hm, hy₂D⟩
      exact absurd hmem.2 (not_le_of_gt hlt)
    have hnot2 : x₁ ∉ Set.Icc (a y₂) (b y₂) := by
      intro hmem
      exact hnot (hsym ((mem_sec hy₂D).mp hmem).1)
    have hx₁_lt : x₁ < a y₂ := by
      by_contra hge
      push Not at hge
      exact hnot2 ⟨hge, hx.trans h2_sec.2⟩
    have hcontra : a y₂ ≤ a y₁ := ha_anti hy₁D hy₂D hlt.le
    exact absurd (h1_sec.1.trans_lt hx₁_lt) (not_lt_of_ge hcontra)
  exact ⟨hb_anti, (nam_iff_antitone_boundsOn_of_Icc hsec hle haD hbD).mpr ⟨ha_anti, hb_anti⟩⟩

end Propositions

end ShimerSmithAssortativeSearch
