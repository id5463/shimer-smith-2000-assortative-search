/-
Copyright (c) 2026 Formalization of Shimer & Smith (2000). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShimerSmithAssortativeSearch.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Log-Supermodularity Calculus, Karlin–Rinott Preservation, and Unimodality

This module establishes the analytical machinery for log-supermodular and log-submodular
functions used in Shimer & Smith (2000):
* Product preservation (`LogSupermodular.mul`, `LogSubmodular.mul`) and lattice-indicator
  characterization (`logSupermodular_indicator_iff_isLatticePAM`).
* **Karlin–Rinott (1980)** bivariate integral preservation of log-supermodularity and
  log-submodularity, in both discrete `Finset` sum (`karlin_rinott_finset`) and continuous
  product-measure integral (`karlin_rinott_integral`, `karlin_rinott_integralOn`) forms.
* **$C^2$ differential characterization**: on strictly positive functions,
  `LogSupermodularOn f A B` holds if and only if `f * f_xy ≥ f_x * f_y` (equivalently
  `(log f)_xy ≥ 0`), with dual statements for `LogSubmodularOn` and strict versions.
* **Single-crossing and unimodality preservation**: Karlin single-crossing preservation under
  log-supermodular kernels (`lspm_single_crossing_integral`), monotone likelihood ratio /
  conditional expectation preservation (`lspm_monotone_conditional_expectation_integral`),
  and strong quasiconcavity / unimodality (`quasiconcave_of_deriv_single_crossing`).
-/

open MeasureTheory Set Filter
open scoped Topology

namespace ShimerSmithAssortativeSearch

/-! ### Product and Structural Preservation of Log-Supermodularity -/

section AlgebraicLSPM

variable {α β : Type*} [Preorder α] [Preorder β]

theorem LogSupermodular.mul {f g : α → β → ℝ}
    (hf : LogSupermodular f) (hg : LogSupermodular g) :
    LogSupermodular (fun x y => f x y * g x y) := by
  refine ⟨fun x y => mul_nonneg (hf.1 x y) (hg.1 x y), fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  calc
    (f x₁ y₂ * g x₁ y₂) * (f x₂ y₁ * g x₂ y₁)
        = (f x₁ y₂ * f x₂ y₁) * (g x₁ y₂ * g x₂ y₁) := by ring
    _ ≤ (f x₁ y₁ * f x₂ y₂) * (g x₁ y₁ * g x₂ y₂) := by
        exact mul_le_mul (hf.2 hx hy) (hg.2 hx hy)
          (mul_nonneg (hg.1 x₁ y₂) (hg.1 x₂ y₁)) (mul_nonneg (hf.1 x₁ y₁) (hf.1 x₂ y₂))
    _ = (f x₁ y₁ * g x₁ y₁) * (f x₂ y₂ * g x₂ y₂) := by ring

theorem LogSupermodularOn.mul {f g : α → β → ℝ} {A : Set α} {B : Set β}
    (hf : LogSupermodularOn f A B) (hg : LogSupermodularOn g A B) :
    LogSupermodularOn (fun x y => f x y * g x y) A B := by
  refine ⟨fun x hx y hy => mul_nonneg (hf.1 x hx y hy) (hg.1 x hx y hy), ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  calc
    (f x₁ y₂ * g x₁ y₂) * (f x₂ y₁ * g x₂ y₁)
        = (f x₁ y₂ * f x₂ y₁) * (g x₁ y₂ * g x₂ y₁) := by ring
    _ ≤ (f x₁ y₁ * f x₂ y₂) * (g x₁ y₁ * g x₂ y₂) := by
        exact mul_le_mul (hf.2 hx₁ hx₂ hx hy₁ hy₂ hy) (hg.2 hx₁ hx₂ hx hy₁ hy₂ hy)
          (mul_nonneg (hg.1 x₁ hx₁ y₂ hy₂) (hg.1 x₂ hx₂ y₁ hy₁))
          (mul_nonneg (hf.1 x₁ hx₁ y₁ hy₁) (hf.1 x₂ hx₂ y₂ hy₂))
    _ = (f x₁ y₁ * g x₁ y₁) * (f x₂ y₂ * g x₂ y₂) := by ring

theorem LogSubmodular.mul {f g : α → β → ℝ}
    (hf : LogSubmodular f) (hg : LogSubmodular g) :
    LogSubmodular (fun x y => f x y * g x y) := by
  refine ⟨fun x y => mul_nonneg (hf.1 x y) (hg.1 x y), fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  calc
    (f x₁ y₁ * g x₁ y₁) * (f x₂ y₂ * g x₂ y₂)
        = (f x₁ y₁ * f x₂ y₂) * (g x₁ y₁ * g x₂ y₂) := by ring
    _ ≤ (f x₁ y₂ * f x₂ y₁) * (g x₁ y₂ * g x₂ y₁) := by
        exact mul_le_mul (hf.2 hx hy) (hg.2 hx hy)
          (mul_nonneg (hg.1 x₁ y₁) (hg.1 x₂ y₂)) (mul_nonneg (hf.1 x₁ y₂) (hf.1 x₂ y₁))
    _ = (f x₁ y₂ * g x₁ y₂) * (f x₂ y₁ * g x₂ y₁) := by ring

theorem LogSubmodularOn.mul {f g : α → β → ℝ} {A : Set α} {B : Set β}
    (hf : LogSubmodularOn f A B) (hg : LogSubmodularOn g A B) :
    LogSubmodularOn (fun x y => f x y * g x y) A B := by
  refine ⟨fun x hx y hy => mul_nonneg (hf.1 x hx y hy) (hg.1 x hx y hy), ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  calc
    (f x₁ y₁ * g x₁ y₁) * (f x₂ y₂ * g x₂ y₂)
        = (f x₁ y₁ * f x₂ y₂) * (g x₁ y₁ * g x₂ y₂) := by ring
    _ ≤ (f x₁ y₂ * f x₂ y₁) * (g x₁ y₂ * g x₂ y₁) := by
        exact mul_le_mul (hf.2 hx₁ hx₂ hx hy₁ hy₂ hy) (hg.2 hx₁ hx₂ hx hy₁ hy₂ hy)
          (mul_nonneg (hg.1 x₁ hx₁ y₁ hy₁) (hg.1 x₂ hx₂ y₂ hy₂))
          (mul_nonneg (hf.1 x₁ hx₁ y₂ hy₂) (hf.1 x₂ hx₂ y₁ hy₁))
    _ = (f x₁ y₂ * g x₁ y₂) * (f x₂ y₁ * g x₂ y₁) := by ring

theorem LogSupermodular.const_mul {f : α → β → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : LogSupermodular f) : LogSupermodular (fun x y => c * f x y) := by
  refine ⟨fun x y => mul_nonneg hc (hf.1 x y), fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  calc
    (c * f x₁ y₂) * (c * f x₂ y₁) = (c * c) * (f x₁ y₂ * f x₂ y₁) := by ring
    _ ≤ (c * c) * (f x₁ y₁ * f x₂ y₂) := by
        exact mul_le_mul_of_nonneg_left (hf.2 hx hy) (mul_nonneg hc hc)
    _ = (c * f x₁ y₁) * (c * f x₂ y₂) := by ring

theorem LogSupermodular.symm {f : α → α → ℝ} (hf : LogSupermodular f) :
    LogSupermodular (fun x y => f y x) := by
  refine ⟨fun x y => hf.1 y x, fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  simpa [mul_comm] using hf.2 hy hx

/-- Indicator of a matching set `M` is log-supermodular if and only if `M` satisfies `IsLatticePAM`. -/
theorem logSupermodular_indicator_iff_isLatticePAM (M : Set (α × β))
    [DecidablePred (· ∈ M)] :
    LogSupermodular (fun x y => if (x, y) ∈ M then (1 : ℝ) else 0) ↔ IsLatticePAM M := by
  constructor
  · rintro ⟨_, hlog⟩ x₁ x₂ y₁ y₂ hx hy h₁₂ h₂₁
    have h := hlog hx hy
    simp only [h₁₂, h₂₁, ↓reduceIte, mul_one] at h
    by_cases h₁₁ : (x₁, y₁) ∈ M <;> by_cases h₂₂ : (x₂, y₂) ∈ M
    · exact ⟨h₁₁, h₂₂⟩
    · simp [h₁₁, h₂₂] at h; norm_num at h
    · simp [h₁₁, h₂₂] at h; norm_num at h
    · simp [h₁₁, h₂₂] at h; norm_num at h
  · intro hpam
    refine ⟨fun x y => by dsimp only; split_ifs <;> norm_num, fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
    by_cases h₁₂ : (x₁, y₂) ∈ M <;> by_cases h₂₁ : (x₂, y₁) ∈ M
    · have ⟨h₁₁, h₂₂⟩ := hpam hx hy h₁₂ h₂₁
      simp [h₁₂, h₂₁, h₁₁, h₂₂]
    · simp [h₁₂, h₂₁]; split_ifs <;> norm_num
    · simp [h₁₂, h₂₁]; split_ifs <;> norm_num
    · simp [h₁₂, h₂₁]; split_ifs <;> norm_num

end AlgebraicLSPM

/-! ### Karlin–Rinott Bivariate Sum & Integral Preservation of Log-Supermodularity -/

section KarlinRinott

/-- **Karlin–Rinott (Discrete Finset Sum Form)**:
If `K : α → β → ℝ` and `G : β → γ → ℝ` are log-supermodular and `β` is linearly ordered,
then `H(x, z) = ∑ y ∈ s, K(x, y) * G(y, z)` is log-supermodular. -/
theorem karlin_rinott_finset {α β γ : Type*} [Preorder α] [LinearOrder β] [Preorder γ]
    (s : Finset β) {K : α → β → ℝ} {G : β → γ → ℝ}
    (hK : LogSupermodular K) (hG : LogSupermodular G) :
    LogSupermodular (fun x z => ∑ y ∈ s, K x y * G y z) := by
  refine ⟨fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hK.1 x y) (hG.1 y z), ?_⟩
  intro x₁ x₂ z₁ z₂ hx hz
  rw [← sub_nonneg]
  set Δ : β → β → ℝ := fun y₁ y₂ =>
    (K x₁ y₁ * G y₁ z₁) * (K x₂ y₂ * G y₂ z₂) - (K x₁ y₁ * G y₁ z₂) * (K x₂ y₂ * G y₂ z₁)
  have h1 :
      (∑ y ∈ s, K x₁ y * G y z₁) * (∑ y ∈ s, K x₂ y * G y z₂) -
      (∑ y ∈ s, K x₁ y * G y z₂) * (∑ y ∈ s, K x₂ y * G y z₁) =
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂ := by
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_mul_sum]
  have h2 :
      2 * ((∑ y ∈ s, K x₁ y * G y z₁) * (∑ y ∈ s, K x₂ y * G y z₂) -
           (∑ y ∈ s, K x₁ y * G y z₂) * (∑ y ∈ s, K x₂ y * G y z₁)) =
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
    rw [h1]
    calc
      2 * ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂
          = (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂) + ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂ := two_mul _
      _ = (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂) + ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₂ y₁ := by
            rw [Finset.sum_comm (s := s) (t := s)]
      _ = ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
            simp_rw [← Finset.sum_add_distrib]
  have hnonneg : 0 ≤ ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
    refine Finset.sum_nonneg fun y₁ _ => Finset.sum_nonneg fun y₂ _ => ?_
    have hfac : Δ y₁ y₂ + Δ y₂ y₁ =
        (K x₁ y₁ * K x₂ y₂ - K x₁ y₂ * K x₂ y₁) * (G y₁ z₁ * G y₂ z₂ - G y₁ z₂ * G y₂ z₁) := by
      simp only [Δ]; ring
    rw [hfac]
    rcases le_total y₁ y₂ with hy | hy
    · exact mul_nonneg (sub_nonneg.mpr (hK.2 hx hy)) (sub_nonneg.mpr (hG.2 hy hz))
    · refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith [hK.2 hx hy]))
        (sub_nonpos.mpr (by linarith [hG.2 hy hz]))
  linarith

/-- Restricted-domain discrete Karlin–Rinott theorem. -/
theorem karlin_rinott_finsetOn {α β γ : Type*} [Preorder α] [LinearOrder β] [Preorder γ]
    (s : Finset β) {A : Set α} {C : Set γ} {K : α → β → ℝ} {G : β → γ → ℝ}
    (hK : LogSupermodularOn K A (↑s : Set β)) (hG : LogSupermodularOn G (↑s : Set β) C) :
    LogSupermodularOn (fun x z => ∑ y ∈ s, K x y * G y z) A C := by
  refine ⟨fun x hx z hz =>
    Finset.sum_nonneg fun y hy => mul_nonneg (hK.1 x hx y hy) (hG.1 y hy z hz), ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx z₁ z₂ hz₁ hz₂ hz
  rw [← sub_nonneg]
  set Δ : β → β → ℝ := fun y₁ y₂ =>
    (K x₁ y₁ * G y₁ z₁) * (K x₂ y₂ * G y₂ z₂) - (K x₁ y₁ * G y₁ z₂) * (K x₂ y₂ * G y₂ z₁)
  have h1 :
      (∑ y ∈ s, K x₁ y * G y z₁) * (∑ y ∈ s, K x₂ y * G y z₂) -
      (∑ y ∈ s, K x₁ y * G y z₂) * (∑ y ∈ s, K x₂ y * G y z₁) =
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂ := by
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_mul_sum]
  have h2 :
      2 * ((∑ y ∈ s, K x₁ y * G y z₁) * (∑ y ∈ s, K x₂ y * G y z₂) -
           (∑ y ∈ s, K x₁ y * G y z₂) * (∑ y ∈ s, K x₂ y * G y z₁)) =
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
    rw [h1]
    calc
      2 * ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂
          = (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂) + ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂ := two_mul _
      _ = (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂) + ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₂ y₁ := by
            rw [Finset.sum_comm (s := s) (t := s)]
      _ = ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
            simp_rw [← Finset.sum_add_distrib]
  have hnonneg : 0 ≤ ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
    refine Finset.sum_nonneg fun y₁ hy₁ => Finset.sum_nonneg fun y₂ hy₂ => ?_
    have hfac : Δ y₁ y₂ + Δ y₂ y₁ =
        (K x₁ y₁ * K x₂ y₂ - K x₁ y₂ * K x₂ y₁) * (G y₁ z₁ * G y₂ z₂ - G y₁ z₂ * G y₂ z₁) := by
      simp only [Δ]; ring
    rw [hfac]
    rcases le_total y₁ y₂ with hy | hy
    · exact mul_nonneg
        (sub_nonneg.mpr (hK.2 hx₁ hx₂ hx hy₁ hy₂ hy))
        (sub_nonneg.mpr (hG.2 hy₁ hy₂ hy hz₁ hz₂ hz))
    · refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith [hK.2 hx₁ hx₂ hx hy₂ hy₁ hy]))
        (sub_nonpos.mpr (by linarith [hG.2 hy₂ hy₁ hy hz₁ hz₂ hz]))
  linarith

/-- **Karlin–Rinott (Continuous Measure-Integral Form)**:
If `K : α → β → ℝ` and `G : β → γ → ℝ` are log-supermodular, `β` is linearly ordered,
and `y ↦ K x y * G y z` is `μ`-integrable for all `x, z`, then
`H(x, z) = ∫ y, K x y * G y z ∂μ` is log-supermodular. -/
theorem karlin_rinott_integral {α β γ : Type*} [Preorder α] [LinearOrder β] [Preorder γ]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] {K : α → β → ℝ} {G : β → γ → ℝ}
    (hK : LogSupermodular K) (hG : LogSupermodular G)
    (h_int : ∀ x z, Integrable (fun y => K x y * G y z) μ) :
    LogSupermodular (fun x z => ∫ y, K x y * G y z ∂μ) := by
  refine ⟨fun x z => integral_nonneg fun y => mul_nonneg (hK.1 x y) (hG.1 y z), ?_⟩
  intro x₁ x₂ z₁ z₂ hx hz
  rw [← sub_nonneg]
  set f₁₁ : β → ℝ := fun y => K x₁ y * G y z₁
  set f₂₂ : β → ℝ := fun y => K x₂ y * G y z₂
  set f₁₂ : β → ℝ := fun y => K x₁ y * G y z₂
  set f₂₁ : β → ℝ := fun y => K x₂ y * G y z₁
  set Δ : β × β → ℝ := fun p => f₁₁ p.1 * f₂₂ p.2 - f₁₂ p.1 * f₂₁ p.2
  have hΔ_int : Integrable Δ (μ.prod μ) :=
    ((h_int x₁ z₁).mul_prod (h_int x₂ z₂)).sub ((h_int x₁ z₂).mul_prod (h_int x₂ z₁))
  have hΔ_swap_int : Integrable (fun p : β × β => Δ p.swap) (μ.prod μ) := hΔ_int.swap
  have hprod1 :
      (∫ y, f₁₁ y ∂μ) * (∫ y, f₂₂ y ∂μ) = ∫ p : β × β, f₁₁ p.1 * f₂₂ p.2 ∂μ.prod μ :=
    (integral_prod_mul f₁₁ f₂₂).symm
  have hprod2 :
      (∫ y, f₁₂ y ∂μ) * (∫ y, f₂₁ y ∂μ) = ∫ p : β × β, f₁₂ p.1 * f₂₁ p.2 ∂μ.prod μ :=
    (integral_prod_mul f₁₂ f₂₁).symm
  have hsub_eq :
      (∫ y, f₁₁ y ∂μ) * (∫ y, f₂₂ y ∂μ) - (∫ y, f₁₂ y ∂μ) * (∫ y, f₂₁ y ∂μ) =
        ∫ p : β × β, Δ p ∂μ.prod μ := by
    rw [hprod1, hprod2, ← integral_sub ((h_int x₁ z₁).mul_prod (h_int x₂ z₂))
      ((h_int x₁ z₂).mul_prod (h_int x₂ z₁))]
  have hswap : ∫ p : β × β, Δ p.swap ∂μ.prod μ = ∫ p : β × β, Δ p ∂μ.prod μ :=
    integral_prod_swap Δ
  have h2 :
      2 * ((∫ y, f₁₁ y ∂μ) * (∫ y, f₂₂ y ∂μ) - (∫ y, f₁₂ y ∂μ) * (∫ y, f₂₁ y ∂μ)) =
        ∫ p : β × β, (Δ p + Δ p.swap) ∂μ.prod μ := by
    rw [integral_add hΔ_int hΔ_swap_int, hswap, hsub_eq]
    ring
  have hnonneg : 0 ≤ ∫ p : β × β, (Δ p + Δ p.swap) ∂μ.prod μ := by
    refine integral_nonneg fun p => ?_
    have hfac : Δ p + Δ p.swap =
        (K x₁ p.1 * K x₂ p.2 - K x₁ p.2 * K x₂ p.1) *
          (G p.1 z₁ * G p.2 z₂ - G p.1 z₂ * G p.2 z₁) := by
      simp only [Δ, f₁₁, f₂₂, f₁₂, f₂₁, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [hfac]
    rcases le_total p.1 p.2 with hy | hy
    · exact mul_nonneg (sub_nonneg.mpr (hK.2 hx hy)) (sub_nonneg.mpr (hG.2 hy hz))
    · refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith [hK.2 hx hy]))
        (sub_nonpos.mpr (by linarith [hG.2 hy hz]))
  linarith

/-- Restricted-domain continuous Karlin–Rinott theorem for set integrals on a measurable set `B`. -/
theorem karlin_rinott_integralOn {α β γ : Type*} [Preorder α] [LinearOrder β] [Preorder γ]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ]
    {A : Set α} {B : Set β} {C : Set γ} (hB : MeasurableSet B)
    {K : α → β → ℝ} {G : β → γ → ℝ}
    (hK : LogSupermodularOn K A B) (hG : LogSupermodularOn G B C)
    (h_int : ∀ x ∈ A, ∀ z ∈ C, IntegrableOn (fun y => K x y * G y z) B μ) :
    LogSupermodularOn (fun x z => ∫ y in B, K x y * G y z ∂μ) A C := by
  refine ⟨fun x hx z hz => ?_, ?_⟩
  · exact setIntegral_nonneg hB fun y hy => mul_nonneg (hK.1 x hx y hy) (hG.1 y hy z hz)
  · intro x₁ x₂ hx₁ hx₂ hx z₁ z₂ hz₁ hz₂ hz
    rw [← sub_nonneg]
    set μB := μ.restrict B
    set f₁₁ : β → ℝ := fun y => K x₁ y * G y z₁
    set f₂₂ : β → ℝ := fun y => K x₂ y * G y z₂
    set f₁₂ : β → ℝ := fun y => K x₁ y * G y z₂
    set f₂₁ : β → ℝ := fun y => K x₂ y * G y z₁
    set Δ : β × β → ℝ := fun p => f₁₁ p.1 * f₂₂ p.2 - f₁₂ p.1 * f₂₁ p.2
    have hΔ_int : Integrable Δ (μB.prod μB) :=
      ((h_int x₁ hx₁ z₁ hz₁).mul_prod (h_int x₂ hx₂ z₂ hz₂)).sub
        ((h_int x₁ hx₁ z₂ hz₂).mul_prod (h_int x₂ hx₂ z₁ hz₁))
    have hΔ_swap_int : Integrable (fun p : β × β => Δ p.swap) (μB.prod μB) := hΔ_int.swap
    have hprod1 :
        (∫ y, f₁₁ y ∂μB) * (∫ y, f₂₂ y ∂μB) = ∫ p : β × β, f₁₁ p.1 * f₂₂ p.2 ∂μB.prod μB :=
      (integral_prod_mul f₁₁ f₂₂).symm
    have hprod2 :
        (∫ y, f₁₂ y ∂μB) * (∫ y, f₂₁ y ∂μB) = ∫ p : β × β, f₁₂ p.1 * f₂₁ p.2 ∂μB.prod μB :=
      (integral_prod_mul f₁₂ f₂₁).symm
    have hsub_eq :
        (∫ y, f₁₁ y ∂μB) * (∫ y, f₂₂ y ∂μB) - (∫ y, f₁₂ y ∂μB) * (∫ y, f₂₁ y ∂μB) =
          ∫ p : β × β, Δ p ∂μB.prod μB := by
      rw [hprod1, hprod2, ← integral_sub ((h_int x₁ hx₁ z₁ hz₁).mul_prod (h_int x₂ hx₂ z₂ hz₂))
        ((h_int x₁ hx₁ z₂ hz₂).mul_prod (h_int x₂ hx₂ z₁ hz₁))]
    have hswap : ∫ p : β × β, Δ p.swap ∂μB.prod μB = ∫ p : β × β, Δ p ∂μB.prod μB :=
      integral_prod_swap Δ
    have h2 :
        2 * ((∫ y in B, K x₁ y * G y z₁ ∂μ) * (∫ y in B, K x₂ y * G y z₂ ∂μ) -
             (∫ y in B, K x₁ y * G y z₂ ∂μ) * (∫ y in B, K x₂ y * G y z₁ ∂μ)) =
          ∫ p : β × β, (Δ p + Δ p.swap) ∂μB.prod μB := by
      change 2 * ((∫ y, f₁₁ y ∂μB) * (∫ y, f₂₂ y ∂μB) - (∫ y, f₁₂ y ∂μB) * (∫ y, f₂₁ y ∂μB)) = _
      rw [integral_add hΔ_int hΔ_swap_int, hswap, hsub_eq]
      ring
    have hae : ∀ᵐ p : β × β ∂μB.prod μB, p.1 ∈ B ∧ p.2 ∈ B := by
      change ∀ᵐ p : β × β ∂(μ.restrict B).prod (μ.restrict B), p ∈ B ×ˢ B
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (hB.prod hB)
    have hnonneg : 0 ≤ ∫ p : β × β, (Δ p + Δ p.swap) ∂μB.prod μB := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae] with p hp
      have hfac : Δ p + Δ p.swap =
          (K x₁ p.1 * K x₂ p.2 - K x₁ p.2 * K x₂ p.1) *
            (G p.1 z₁ * G p.2 z₂ - G p.1 z₂ * G p.2 z₁) := by
        simp only [Δ, f₁₁, f₂₂, f₁₂, f₂₁, Prod.fst_swap, Prod.snd_swap]
        ring
      rw [hfac]
      rcases le_total p.1 p.2 with hy | hy
      · exact mul_nonneg
          (sub_nonneg.mpr (hK.2 hx₁ hx₂ hx hp.1 hp.2 hy))
          (sub_nonneg.mpr (hG.2 hp.1 hp.2 hy hz₁ hz₂ hz))
      · refine mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (by linarith [hK.2 hx₁ hx₂ hx hp.2 hp.1 hy]))
          (sub_nonpos.mpr (by linarith [hG.2 hp.2 hp.1 hy hz₁ hz₂ hz]))
    linarith

/-- Mixed Karlin–Rinott theorem: integrating a log-supermodular kernel against a
log-submodular function yields a log-submodular integral. -/
theorem karlin_rinott_submodular_integral {α β γ : Type*} [Preorder α] [LinearOrder β]
    [Preorder γ] [MeasurableSpace β] (μ : Measure β) [SFinite μ]
    {K : α → β → ℝ} {G : β → γ → ℝ} (hK : LogSupermodular K) (hG : LogSubmodular G)
    (h_int : ∀ x z, Integrable (fun y => K x y * G y z) μ) :
    LogSubmodular (fun x z => ∫ y, K x y * G y z ∂μ) := by
  refine ⟨fun x z => integral_nonneg fun y => mul_nonneg (hK.1 x y) (hG.1 y z), ?_⟩
  intro x₁ x₂ z₁ z₂ hx hz
  rw [← sub_nonneg]
  set f₁₂ : β → ℝ := fun y => K x₁ y * G y z₂
  set f₂₁ : β → ℝ := fun y => K x₂ y * G y z₁
  set f₁₁ : β → ℝ := fun y => K x₁ y * G y z₁
  set f₂₂ : β → ℝ := fun y => K x₂ y * G y z₂
  set Δ : β × β → ℝ := fun p => f₁₂ p.1 * f₂₁ p.2 - f₁₁ p.1 * f₂₂ p.2
  have hΔ_int : Integrable Δ (μ.prod μ) :=
    ((h_int x₁ z₂).mul_prod (h_int x₂ z₁)).sub ((h_int x₁ z₁).mul_prod (h_int x₂ z₂))
  have hΔ_swap_int : Integrable (fun p : β × β => Δ p.swap) (μ.prod μ) := hΔ_int.swap
  have hsub_eq :
      (∫ y, f₁₂ y ∂μ) * (∫ y, f₂₁ y ∂μ) - (∫ y, f₁₁ y ∂μ) * (∫ y, f₂₂ y ∂μ) =
        ∫ p : β × β, Δ p ∂μ.prod μ := by
    rw [← integral_prod_mul f₁₂ f₂₁, ← integral_prod_mul f₁₁ f₂₂,
      ← integral_sub ((h_int x₁ z₂).mul_prod (h_int x₂ z₁)) ((h_int x₁ z₁).mul_prod (h_int x₂ z₂))]
  have h2 :
      2 * ((∫ y, f₁₂ y ∂μ) * (∫ y, f₂₁ y ∂μ) - (∫ y, f₁₁ y ∂μ) * (∫ y, f₂₂ y ∂μ)) =
        ∫ p : β × β, (Δ p + Δ p.swap) ∂μ.prod μ := by
    rw [integral_add hΔ_int hΔ_swap_int, integral_prod_swap Δ, hsub_eq]
    ring
  have hnonneg : 0 ≤ ∫ p : β × β, (Δ p + Δ p.swap) ∂μ.prod μ := by
    refine integral_nonneg fun p => ?_
    have hfac : Δ p + Δ p.swap =
        (K x₁ p.1 * K x₂ p.2 - K x₁ p.2 * K x₂ p.1) *
          (G p.2 z₁ * G p.1 z₂ - G p.1 z₁ * G p.2 z₂) := by
      simp only [Δ, f₁₁, f₂₂, f₁₂, f₂₁, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [hfac]
    rcases le_total p.1 p.2 with hy | hy
    · refine mul_nonneg (sub_nonneg.mpr (hK.2 hx hy))
        (sub_nonneg.mpr (by linarith [hG.2 hy hz]))
    · refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith [hK.2 hx hy]))
        (sub_nonpos.mpr (by linarith [hG.2 hy hz]))
  linarith

end KarlinRinott

/-! ### $C^2$ Differential Characterization of Log-Supermodularity and Log-Submodularity -/

section C2Characterization

/-- On positive `C^2` functions, log-supermodularity on `A × B` implies
`f x y * f_xy x y ≥ f_x x y * f_y x y` at every interior point `(x, y) ∈ interior A × interior B`. -/
theorem cross_ineq_of_logSupermodularOn {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hLSPM : LogSupermodularOn f A B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    {x y : ℝ} (hx : x ∈ interior A) (hy : y ∈ interior B)
    (hfx : ∀ y' ∈ B, HasDerivAt (fun t => f t y') (f_x x y') x)
    (hfy : HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : HasDerivAt (fun s => f_x x s) (f_xy x y) y) :
    f_x x y * f_y x y ≤ f x y * f_xy x y := by
  have hxA : x ∈ A := interior_subset hx
  have hyB : y ∈ B := interior_subset hy
  have hmono : ∀ y₁ ∈ B, ∀ y₂ ∈ B, y₁ ≤ y₂ →
      f_x x y₁ / f x y₁ ≤ f_x x y₂ / f x y₂ := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    have hdiff_le : ∀ᶠ t in 𝓝[>] x,
        (f t y₁ - f x y₁) / (t - x) / f x y₁ ≤ (f t y₂ - f x y₂) / (t - x) / f x y₂ := by
      have hA_nhds : A ∈ 𝓝[>] x := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx)
      filter_upwards [hA_nhds, self_mem_nhdsWithin] with t htA htx
      have htx_lt : x < t := htx
      have hlog := hLSPM.2 hxA htA htx_lt.le hy₁ hy₂ hy₁₂
      have hf1 := hf_pos x hxA y₁ hy₁
      have hf2 := hf_pos x hxA y₂ hy₂
      have hnum : (f t y₁ - f x y₁) * f x y₂ ≤ (f t y₂ - f x y₂) * f x y₁ := by linarith
      have hdiv : (f t y₁ - f x y₁) / f x y₁ ≤ (f t y₂ - f x y₂) / f x y₂ := by
        rw [div_le_div_iff₀ hf1 hf2]
        exact hnum
      have hsub_pos : 0 < t - x := sub_pos.mpr htx_lt
      calc
        (f t y₁ - f x y₁) / (t - x) / f x y₁
            = (f t y₁ - f x y₁) / f x y₁ / (t - x) := by ring
        _ ≤ (f t y₂ - f x y₂) / f x y₂ / (t - x) :=
            div_le_div_of_nonneg_right hdiv hsub_pos.le
        _ = (f t y₂ - f x y₂) / (t - x) / f x y₂ := by ring
    have hlim1 : Tendsto (fun t => (f t y₁ - f x y₁) / (t - x) / f x y₁)
        (𝓝[>] x) (𝓝 (f_x x y₁ / f x y₁)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp (hfx y₁ hy₁)).mono_left
        (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun _ h => ne_of_gt h))
      simpa only [slope_def_field] using ht.div_const (f x y₁)
    have hlim2 : Tendsto (fun t => (f t y₂ - f x y₂) / (t - x) / f x y₂)
        (𝓝[>] x) (𝓝 (f_x x y₂ / f x y₂)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp (hfx y₂ hy₂)).mono_left
        (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun _ h => ne_of_gt h))
      simpa only [slope_def_field] using ht.div_const (f x y₂)
    exact le_of_tendsto_of_tendsto hlim1 hlim2 hdiff_le
  have hq : HasDerivAt (fun s => f_x x s / f x s)
      ((f_xy x y * f x y - f_x x y * f_y x y) / (f x y) ^ 2) y :=
    hfxy.div hfy (hf_pos x hxA y hyB).ne'
  have hderiv_nonneg : 0 ≤ (f_xy x y * f x y - f_x x y * f_y x y) / (f x y) ^ 2 := by
    have hB_nhds : B ∈ 𝓝[>] y := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hy)
    have hnonneg : ∀ᶠ s in 𝓝[>] y, 0 ≤ (f_x x s / f x s - f_x x y / f x y) / (s - y) := by
      filter_upwards [hB_nhds, self_mem_nhdsWithin] with s hsB hsy
      have hle := hmono y hyB s hsB (le_of_lt hsy)
      exact div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hsy).le
    have hlim : Tendsto (fun s => (f_x x s / f x s - f_x x y / f x y) / (s - y))
        (𝓝[>] y) (𝓝 ((f_xy x y * f x y - f_x x y * f_y x y) / (f x y) ^ 2)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hq).mono_left
        (nhdsWithin_mono y (show Set.Ioi y ⊆ {y}ᶜ from fun _ h => ne_of_gt h))).congr
          (fun s => slope_def_field (fun s => f_x x s / f x s) y s)
    exact ge_of_tendsto hlim hnonneg
  have hf2_pos : 0 < (f x y) ^ 2 := sq_pos_of_pos (hf_pos x hxA y hyB)
  rw [le_div_iff₀ hf2_pos, zero_mul] at hderiv_nonneg
  linarith

/-- Dual $C^2$ necessary condition for log-submodularity. -/
theorem cross_ineq_of_logSubmodularOn {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hLSBM : LogSubmodularOn f A B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    {x y : ℝ} (hx : x ∈ interior A) (hy : y ∈ interior B)
    (hfx : ∀ y' ∈ B, HasDerivAt (fun t => f t y') (f_x x y') x)
    (hfy : HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : HasDerivAt (fun s => f_x x s) (f_xy x y) y) :
    f x y * f_xy x y ≤ f_x x y * f_y x y := by
  have hxA : x ∈ A := interior_subset hx
  have hyB : y ∈ B := interior_subset hy
  have hanti : ∀ y₁ ∈ B, ∀ y₂ ∈ B, y₁ ≤ y₂ →
      f_x x y₂ / f x y₂ ≤ f_x x y₁ / f x y₁ := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    have hdiff_le : ∀ᶠ t in 𝓝[>] x,
        (f t y₂ - f x y₂) / (t - x) / f x y₂ ≤ (f t y₁ - f x y₁) / (t - x) / f x y₁ := by
      have hA_nhds : A ∈ 𝓝[>] x := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx)
      filter_upwards [hA_nhds, self_mem_nhdsWithin] with t htA htx
      have htx_lt : x < t := htx
      have hlog := hLSBM.2 hxA htA htx_lt.le hy₁ hy₂ hy₁₂
      have hf1 := hf_pos x hxA y₁ hy₁
      have hf2 := hf_pos x hxA y₂ hy₂
      have hnum : (f t y₂ - f x y₂) * f x y₁ ≤ (f t y₁ - f x y₁) * f x y₂ := by linarith
      have hdiv : (f t y₂ - f x y₂) / f x y₂ ≤ (f t y₁ - f x y₁) / f x y₁ := by
        rw [div_le_div_iff₀ hf2 hf1]
        exact hnum
      have hsub_pos : 0 < t - x := sub_pos.mpr htx_lt
      calc
        (f t y₂ - f x y₂) / (t - x) / f x y₂
            = (f t y₂ - f x y₂) / f x y₂ / (t - x) := by ring
        _ ≤ (f t y₁ - f x y₁) / f x y₁ / (t - x) :=
            div_le_div_of_nonneg_right hdiv hsub_pos.le
        _ = (f t y₁ - f x y₁) / (t - x) / f x y₁ := by ring
    have hlim1 : Tendsto (fun t => (f t y₁ - f x y₁) / (t - x) / f x y₁)
        (𝓝[>] x) (𝓝 (f_x x y₁ / f x y₁)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp (hfx y₁ hy₁)).mono_left
        (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun _ h => ne_of_gt h))
      simpa only [slope_def_field] using ht.div_const (f x y₁)
    have hlim2 : Tendsto (fun t => (f t y₂ - f x y₂) / (t - x) / f x y₂)
        (𝓝[>] x) (𝓝 (f_x x y₂ / f x y₂)) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp (hfx y₂ hy₂)).mono_left
        (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun _ h => ne_of_gt h))
      simpa only [slope_def_field] using ht.div_const (f x y₂)
    exact le_of_tendsto_of_tendsto hlim2 hlim1 hdiff_le
  have hq : HasDerivAt (fun s => f_x x s / f x s)
      ((f_xy x y * f x y - f_x x y * f_y x y) / (f x y) ^ 2) y :=
    hfxy.div hfy (hf_pos x hxA y hyB).ne'
  have hderiv_nonpos : (f_xy x y * f x y - f_x x y * f_y x y) / (f x y) ^ 2 ≤ 0 := by
    have hB_nhds : B ∈ 𝓝[>] y := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hy)
    have hnonpos : ∀ᶠ s in 𝓝[>] y, (f_x x s / f x s - f_x x y / f x y) / (s - y) ≤ 0 := by
      filter_upwards [hB_nhds, self_mem_nhdsWithin] with s hsB hsy
      have hle := hanti y hyB s hsB (le_of_lt hsy)
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hsy).le
    have hlim : Tendsto (fun s => (f_x x s / f x s - f_x x y / f x y) / (s - y))
        (𝓝[>] y) (𝓝 ((f_xy x y * f x y - f_x x y * f_y x y) / (f x y) ^ 2)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hq).mono_left
        (nhdsWithin_mono y (show Set.Ioi y ⊆ {y}ᶜ from fun _ h => ne_of_gt h))).congr
          (fun s => slope_def_field (fun s => f_x x s / f x s) y s)
    exact le_of_tendsto hlim hnonpos
  have hf2_pos : 0 < (f x y) ^ 2 := sq_pos_of_pos (hf_pos x hxA y hyB)
  rw [div_le_iff₀ hf2_pos, zero_mul] at hderiv_nonpos
  linarith

/-- On positive `C^2` functions over convex sets `A, B`, `f * f_xy ≥ f_x * f_y` on
`interior A × interior B` implies `LogSupermodularOn f A B`. -/
theorem logSupermodularOn_of_cross_ineq {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    (hf_cont_x : ∀ y ∈ B, ContinuousOn (fun t => f t y) A)
    (hf_cont_y : ∀ x ∈ A, ContinuousOn (fun s => f x s) B)
    (hfx_cont : ∀ x ∈ interior A, ContinuousOn (f_x x) B)
    (hfx : ∀ x ∈ interior A, ∀ y ∈ B, HasDerivAt (fun t => f t y) (f_x x y) x)
    (hfy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f_x x s) (f_xy x y) y)
    (hineq : ∀ x ∈ interior A, ∀ y ∈ interior B, f_x x y * f_y x y ≤ f x y * f_xy x y) :
    LogSupermodularOn f A B := by
  refine ⟨fun x hx y hy => (hf_pos x hx y hy).le, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have hratio_mono : ∀ x ∈ interior A, f_x x y₁ / f x y₁ ≤ f_x x y₂ / f x y₂ := by
    intro x hx_int
    have hcont : ContinuousOn (fun s => f_x x s / f x s) B :=
      (hfx_cont x hx_int).div (hf_cont_y x (interior_subset hx_int))
        fun s hs => (hf_pos x (interior_subset hx_int) s hs).ne'
    have hderiv : ∀ s ∈ interior B,
        HasDerivWithinAt (fun s => f_x x s / f x s)
          ((f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2) (interior B) s := by
      intro s hs
      exact ((hfxy x hx_int s hs).div (hfy x hx_int s hs)
        (hf_pos x (interior_subset hx_int) s (interior_subset hs)).ne').hasDerivWithinAt
    have hnonneg : ∀ s ∈ interior B,
        0 ≤ (f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2 := by
      intro s hs
      refine div_nonneg ?_ (sq_nonneg _)
      linarith [hineq x hx_int s hs]
    exact monotoneOn_of_hasDerivWithinAt_nonneg hB hcont hderiv hnonneg hy₁ hy₂ hy
  have hlog_cont : ContinuousOn (fun t => Real.log (f t y₂) - Real.log (f t y₁)) A := by
    refine ContinuousOn.sub ?_ ?_
    · exact (hf_cont_x y₂ hy₂).log fun t ht => (hf_pos t ht y₂ hy₂).ne'
    · exact (hf_cont_x y₁ hy₁).log fun t ht => (hf_pos t ht y₁ hy₁).ne'
  have hlog_deriv : ∀ t ∈ interior A,
      HasDerivWithinAt (fun t => Real.log (f t y₂) - Real.log (f t y₁))
        (f_x t y₂ / f t y₂ - f_x t y₁ / f t y₁) (interior A) t := by
    intro t ht
    have h1 := ((hfx t ht y₂ hy₂).log (hf_pos t (interior_subset ht) y₂ hy₂).ne')
    have h2 := ((hfx t ht y₁ hy₁).log (hf_pos t (interior_subset ht) y₁ hy₁).ne')
    exact (h1.sub h2).hasDerivWithinAt
  have hlog_mono := monotoneOn_of_hasDerivWithinAt_nonneg hA hlog_cont hlog_deriv
    (fun t ht => sub_nonneg.mpr (hratio_mono t ht)) hx₁ hx₂ hx
  have hlog_sum :
      Real.log (f x₁ y₂ * f x₂ y₁) ≤ Real.log (f x₁ y₁ * f x₂ y₂) := by
    rw [Real.log_mul (hf_pos x₁ hx₁ y₂ hy₂).ne' (hf_pos x₂ hx₂ y₁ hy₁).ne',
      Real.log_mul (hf_pos x₁ hx₁ y₁ hy₁).ne' (hf_pos x₂ hx₂ y₂ hy₂).ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_sum
  rwa [Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₂ hy₂) (hf_pos x₂ hx₂ y₁ hy₁)),
    Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₁ hy₁) (hf_pos x₂ hx₂ y₂ hy₂))] at hexp

/-- Strict $C^2$ sufficient condition for strict log-supermodularity on convex domains `A, B`. -/
theorem strictLogSupermodularOn_of_cross_lt {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    (hf_cont_x : ∀ y ∈ B, ContinuousOn (fun t => f t y) A)
    (hf_cont_y : ∀ x ∈ A, ContinuousOn (fun s => f x s) B)
    (hfx_cont : ∀ x ∈ interior A, ContinuousOn (f_x x) B)
    (hfx : ∀ x ∈ interior A, ∀ y ∈ B, HasDerivAt (fun t => f t y) (f_x x y) x)
    (hfy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f_x x s) (f_xy x y) y)
    (hlt : ∀ x ∈ interior A, ∀ y ∈ interior B, f_x x y * f_y x y < f x y * f_xy x y) :
    StrictLogSupermodularOn f A B := by
  refine ⟨fun x hx y hy => (hf_pos x hx y hy).le, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have hratio_mono : ∀ x ∈ interior A, f_x x y₁ / f x y₁ < f_x x y₂ / f x y₂ := by
    intro x hx_int
    have hcont : ContinuousOn (fun s => f_x x s / f x s) B :=
      (hfx_cont x hx_int).div (hf_cont_y x (interior_subset hx_int))
        fun s hs => (hf_pos x (interior_subset hx_int) s hs).ne'
    have hderiv : ∀ s ∈ interior B,
        HasDerivWithinAt (fun s => f_x x s / f x s)
          ((f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2) (interior B) s := by
      intro s hs
      exact ((hfxy x hx_int s hs).div (hfy x hx_int s hs)
        (hf_pos x (interior_subset hx_int) s (interior_subset hs)).ne').hasDerivWithinAt
    have hpos : ∀ s ∈ interior B,
        0 < (f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2 := by
      intro s hs
      refine div_pos ?_ (sq_pos_of_pos (hf_pos x (interior_subset hx_int) s (interior_subset hs)))
      linarith [hlt x hx_int s hs]
    exact strictMonoOn_of_hasDerivWithinAt_pos hB hcont hderiv hpos hy₁ hy₂ hy
  have hlog_cont : ContinuousOn (fun t => Real.log (f t y₂) - Real.log (f t y₁)) A := by
    refine ContinuousOn.sub ?_ ?_
    · exact (hf_cont_x y₂ hy₂).log fun t ht => (hf_pos t ht y₂ hy₂).ne'
    · exact (hf_cont_x y₁ hy₁).log fun t ht => (hf_pos t ht y₁ hy₁).ne'
  have hlog_deriv : ∀ t ∈ interior A,
      HasDerivWithinAt (fun t => Real.log (f t y₂) - Real.log (f t y₁))
        (f_x t y₂ / f t y₂ - f_x t y₁ / f t y₁) (interior A) t := by
    intro t ht
    have h1 := ((hfx t ht y₂ hy₂).log (hf_pos t (interior_subset ht) y₂ hy₂).ne')
    have h2 := ((hfx t ht y₁ hy₁).log (hf_pos t (interior_subset ht) y₁ hy₁).ne')
    exact (h1.sub h2).hasDerivWithinAt
  have hlog_mono := strictMonoOn_of_hasDerivWithinAt_pos hA hlog_cont hlog_deriv
    (fun t ht => sub_pos.mpr (hratio_mono t ht)) hx₁ hx₂ hx
  have hlog_sum :
      Real.log (f x₁ y₂ * f x₂ y₁) < Real.log (f x₁ y₁ * f x₂ y₂) := by
    rw [Real.log_mul (hf_pos x₁ hx₁ y₂ hy₂).ne' (hf_pos x₂ hx₂ y₁ hy₁).ne',
      Real.log_mul (hf_pos x₁ hx₁ y₁ hy₁).ne' (hf_pos x₂ hx₂ y₂ hy₂).ne']
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_sum
  rwa [Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₂ hy₂) (hf_pos x₂ hx₂ y₁ hy₁)),
    Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₁ hy₁) (hf_pos x₂ hx₂ y₂ hy₂))] at hexp

/-- Sufficient $C^2$ condition for log-submodularity on convex domains `A, B`. -/
theorem logSubmodularOn_of_cross_ineq {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    (hf_cont_x : ∀ y ∈ B, ContinuousOn (fun t => f t y) A)
    (hf_cont_y : ∀ x ∈ A, ContinuousOn (fun s => f x s) B)
    (hfx_cont : ∀ x ∈ interior A, ContinuousOn (f_x x) B)
    (hfx : ∀ x ∈ interior A, ∀ y ∈ B, HasDerivAt (fun t => f t y) (f_x x y) x)
    (hfy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f_x x s) (f_xy x y) y)
    (hineq : ∀ x ∈ interior A, ∀ y ∈ interior B, f x y * f_xy x y ≤ f_x x y * f_y x y) :
    LogSubmodularOn f A B := by
  refine ⟨fun x hx y hy => (hf_pos x hx y hy).le, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have hratio_anti : ∀ x ∈ interior A, f_x x y₂ / f x y₂ ≤ f_x x y₁ / f x y₁ := by
    intro x hx_int
    have hcont : ContinuousOn (fun s => f_x x s / f x s) B :=
      (hfx_cont x hx_int).div (hf_cont_y x (interior_subset hx_int))
        fun s hs => (hf_pos x (interior_subset hx_int) s hs).ne'
    have hderiv : ∀ s ∈ interior B,
        HasDerivWithinAt (fun s => f_x x s / f x s)
          ((f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2) (interior B) s := by
      intro s hs
      exact ((hfxy x hx_int s hs).div (hfy x hx_int s hs)
        (hf_pos x (interior_subset hx_int) s (interior_subset hs)).ne').hasDerivWithinAt
    have hnonpos : ∀ s ∈ interior B,
        (f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2 ≤ 0 := by
      intro s hs
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      linarith [hineq x hx_int s hs]
    exact antitoneOn_of_hasDerivWithinAt_nonpos hB hcont hderiv hnonpos hy₁ hy₂ hy
  have hlog_cont : ContinuousOn (fun t => Real.log (f t y₂) - Real.log (f t y₁)) A := by
    refine ContinuousOn.sub ?_ ?_
    · exact (hf_cont_x y₂ hy₂).log fun t ht => (hf_pos t ht y₂ hy₂).ne'
    · exact (hf_cont_x y₁ hy₁).log fun t ht => (hf_pos t ht y₁ hy₁).ne'
  have hlog_deriv : ∀ t ∈ interior A,
      HasDerivWithinAt (fun t => Real.log (f t y₂) - Real.log (f t y₁))
        (f_x t y₂ / f t y₂ - f_x t y₁ / f t y₁) (interior A) t := by
    intro t ht
    have h1 := ((hfx t ht y₂ hy₂).log (hf_pos t (interior_subset ht) y₂ hy₂).ne')
    have h2 := ((hfx t ht y₁ hy₁).log (hf_pos t (interior_subset ht) y₁ hy₁).ne')
    exact (h1.sub h2).hasDerivWithinAt
  have hlog_anti := antitoneOn_of_hasDerivWithinAt_nonpos hA hlog_cont hlog_deriv
    (fun t ht => sub_nonpos.mpr (hratio_anti t ht)) hx₁ hx₂ hx
  have hlog_sum :
      Real.log (f x₁ y₁ * f x₂ y₂) ≤ Real.log (f x₁ y₂ * f x₂ y₁) := by
    rw [Real.log_mul (hf_pos x₁ hx₁ y₁ hy₁).ne' (hf_pos x₂ hx₂ y₂ hy₂).ne',
      Real.log_mul (hf_pos x₁ hx₁ y₂ hy₂).ne' (hf_pos x₂ hx₂ y₁ hy₁).ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_sum
  rwa [Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₁ hy₁) (hf_pos x₂ hx₂ y₂ hy₂)),
    Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₂ hy₂) (hf_pos x₂ hx₂ y₁ hy₁))] at hexp

/-- Strict $C^2$ sufficient condition for strict log-submodularity on convex domains `A, B`. -/
theorem strictLogSubmodularOn_of_cross_lt {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    (hf_cont_x : ∀ y ∈ B, ContinuousOn (fun t => f t y) A)
    (hf_cont_y : ∀ x ∈ A, ContinuousOn (fun s => f x s) B)
    (hfx_cont : ∀ x ∈ interior A, ContinuousOn (f_x x) B)
    (hfx : ∀ x ∈ interior A, ∀ y ∈ B, HasDerivAt (fun t => f t y) (f_x x y) x)
    (hfy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : ∀ x ∈ interior A, ∀ y ∈ interior B, HasDerivAt (fun s => f_x x s) (f_xy x y) y)
    (hlt : ∀ x ∈ interior A, ∀ y ∈ interior B, f x y * f_xy x y < f_x x y * f_y x y) :
    StrictLogSubmodularOn f A B := by
  refine ⟨fun x hx y hy => (hf_pos x hx y hy).le, ?_⟩
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have hratio_anti : ∀ x ∈ interior A, f_x x y₂ / f x y₂ < f_x x y₁ / f x y₁ := by
    intro x hx_int
    have hcont : ContinuousOn (fun s => f_x x s / f x s) B :=
      (hfx_cont x hx_int).div (hf_cont_y x (interior_subset hx_int))
        fun s hs => (hf_pos x (interior_subset hx_int) s hs).ne'
    have hderiv : ∀ s ∈ interior B,
        HasDerivWithinAt (fun s => f_x x s / f x s)
          ((f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2) (interior B) s := by
      intro s hs
      exact ((hfxy x hx_int s hs).div (hfy x hx_int s hs)
        (hf_pos x (interior_subset hx_int) s (interior_subset hs)).ne').hasDerivWithinAt
    have hneg : ∀ s ∈ interior B,
        (f_xy x s * f x s - f_x x s * f_y x s) / (f x s) ^ 2 < 0 := by
      intro s hs
      refine div_neg_of_neg_of_pos ?_
        (sq_pos_of_pos (hf_pos x (interior_subset hx_int) s (interior_subset hs)))
      linarith [hlt x hx_int s hs]
    exact strictAntiOn_of_hasDerivWithinAt_neg hB hcont hderiv hneg hy₁ hy₂ hy
  have hlog_cont : ContinuousOn (fun t => Real.log (f t y₂) - Real.log (f t y₁)) A := by
    refine ContinuousOn.sub ?_ ?_
    · exact (hf_cont_x y₂ hy₂).log fun t ht => (hf_pos t ht y₂ hy₂).ne'
    · exact (hf_cont_x y₁ hy₁).log fun t ht => (hf_pos t ht y₁ hy₁).ne'
  have hlog_deriv : ∀ t ∈ interior A,
      HasDerivWithinAt (fun t => Real.log (f t y₂) - Real.log (f t y₁))
        (f_x t y₂ / f t y₂ - f_x t y₁ / f t y₁) (interior A) t := by
    intro t ht
    have h1 := ((hfx t ht y₂ hy₂).log (hf_pos t (interior_subset ht) y₂ hy₂).ne')
    have h2 := ((hfx t ht y₁ hy₁).log (hf_pos t (interior_subset ht) y₁ hy₁).ne')
    exact (h1.sub h2).hasDerivWithinAt
  have hlog_anti := strictAntiOn_of_hasDerivWithinAt_neg hA hlog_cont hlog_deriv
    (fun t ht => sub_neg.mpr (hratio_anti t ht)) hx₁ hx₂ hx
  have hlog_sum :
      Real.log (f x₁ y₁ * f x₂ y₂) < Real.log (f x₁ y₂ * f x₂ y₁) := by
    rw [Real.log_mul (hf_pos x₁ hx₁ y₁ hy₁).ne' (hf_pos x₂ hx₂ y₂ hy₂).ne',
      Real.log_mul (hf_pos x₁ hx₁ y₂ hy₂).ne' (hf_pos x₂ hx₂ y₁ hy₁).ne']
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog_sum
  rwa [Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₁ hy₁) (hf_pos x₂ hx₂ y₂ hy₂)),
    Real.exp_log (mul_pos (hf_pos x₁ hx₁ y₂ hy₂) (hf_pos x₂ hx₂ y₁ hy₁))] at hexp

/-- **$C^2$ Equivalence on Open Convex Domains**:
For positive `C^2` functions on open convex intervals `A × B`,
`LogSupermodularOn f A B ↔ ∀ x ∈ A, ∀ y ∈ B, f_x x y * f_y x y ≤ f x y * f_xy x y`
and equivalently `0 ≤ ∂_y ∂_x log f(x, y)`. -/
theorem logSupermodularOn_iff_cross_ineq {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAo : IsOpen A) (hBo : IsOpen B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    (hfx : ∀ x ∈ A, ∀ y ∈ B, HasDerivAt (fun t => f t y) (f_x x y) x)
    (hfy : ∀ x ∈ A, ∀ y ∈ B, HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : ∀ x ∈ A, ∀ y ∈ B, HasDerivAt (fun s => f_x x s) (f_xy x y) y) :
    LogSupermodularOn f A B ↔
      ∀ x ∈ A, ∀ y ∈ B, f_x x y * f_y x y ≤ f x y * f_xy x y := by
  constructor
  · intro hLSPM x hx y hy
    exact cross_ineq_of_logSupermodularOn hLSPM hf_pos
      (hAo.interior_eq.symm ▸ hx) (hBo.interior_eq.symm ▸ hy)
      (fun y' hy' => hfx x hx y' hy') (hfy x hx y hy) (hfxy x hx y hy)
  · intro hineq
    refine @logSupermodularOn_of_cross_ineq f f_x f_y f_xy A B hA hB hf_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun y hy x hx => (hfx x hx y hy).continuousAt.continuousWithinAt
    · exact fun x hx y hy => (hfy x hx y hy).continuousAt.continuousWithinAt
    · exact fun x hx y hy => (hfxy x (interior_subset hx) y hy).continuousAt.continuousWithinAt
    · exact fun x hx y hy => hfx x (interior_subset hx) y hy
    · exact fun x hx y hy => hfy x (interior_subset hx) y (interior_subset hy)
    · exact fun x hx y hy => hfxy x (interior_subset hx) y (interior_subset hy)
    · exact fun x hx y hy => hineq x (interior_subset hx) y (interior_subset hy)

/-- Equivalence with `(log f)_xy ≥ 0` on positive `C^2` functions over open convex domains. -/
theorem logSupermodularOn_iff_log_cross_deriv_nonneg {f f_x f_y f_xy : ℝ → ℝ → ℝ}
    {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAo : IsOpen A) (hBo : IsOpen B)
    (hf_pos : ∀ x ∈ A, ∀ y ∈ B, 0 < f x y)
    (hfx : ∀ x ∈ A, ∀ y ∈ B, HasDerivAt (fun t => f t y) (f_x x y) x)
    (hfy : ∀ x ∈ A, ∀ y ∈ B, HasDerivAt (fun s => f x s) (f_y x y) y)
    (hfxy : ∀ x ∈ A, ∀ y ∈ B, HasDerivAt (fun s => f_x x s) (f_xy x y) y) :
    LogSupermodularOn f A B ↔
      ∀ x ∈ A, ∀ y ∈ B,
        0 ≤ deriv (fun s => deriv (fun t => Real.log (f t s)) x) y := by
  rw [logSupermodularOn_iff_cross_ineq hA hB hAo hBo hf_pos hfx hfy hfxy]
  refine forall₄_congr fun x hx y hy => ?_
  have hlog_eq : ∀ᶠ s in 𝓝 y,
      deriv (fun t => Real.log (f t s)) x = f_x x s / f x s := by
    filter_upwards [hBo.mem_nhds hy] with s hs
    exact ((hfx x hx s hs).log (hf_pos x hx s hs).ne').deriv
  have hd : HasDerivAt (fun s => deriv (fun t => Real.log (f t s)) x)
      ((f_xy x y * f x y - f_x x y * f_y x y) / (f x y) ^ 2) y := by
    refine ((hfxy x hx y hy).div (hfy x hx y hy) (hf_pos x hx y hy).ne').congr_of_eventuallyEq
      hlog_eq
  rw [hd.deriv]
  have hf2 : 0 < (f x y) ^ 2 := sq_pos_of_pos (hf_pos x hx y hy)
  constructor
  · intro h
    exact div_nonneg (sub_nonneg.mpr (by linarith)) hf2.le
  · intro h
    rw [le_div_iff₀ hf2, zero_mul] at h
    linarith

end C2Characterization

/-! ### Single-Crossing and Unimodality Preservation -/

section SingleCrossingAndUnimodality

/-- Single crossing from below (`≤ 0` then `≥ 0`). -/
def SingleCrossingUp {β : Type*} [Preorder β] (h : β → ℝ) : Prop :=
  ∃ y₀ : β, (∀ y, y ≤ y₀ → h y ≤ 0) ∧ (∀ y, y₀ < y → 0 ≤ h y)

/-- Single crossing from above (`≥ 0` then `≤ 0`). -/
def SingleCrossingDown {β : Type*} [Preorder β] (h : β → ℝ) : Prop :=
  ∃ y₀ : β, (∀ y, y ≤ y₀ → 0 ≤ h y) ∧ (∀ y, y₀ < y → h y ≤ 0)

/-- **Karlin Single-Crossing Preservation (Finset Sum Form)**:
If `K > 0` is log-supermodular and `h` crosses zero once from below, then
`g(x) = ∑ y ∈ s, K x y * h y` preserves nonnegativity (`0 ≤ g x₁ → 0 ≤ g x₂` for `x₁ ≤ x₂`). -/
theorem lspm_single_crossing_finset {α β : Type*} [Preorder α] [LinearOrder β]
    (s : Finset β) {K : α → β → ℝ} (hK : LogSupermodular K)
    (hK_pos : ∀ x y, 0 < K x y) {h : β → ℝ} (hh : SingleCrossingUp h)
    {x₁ x₂ : α} (hx : x₁ ≤ x₂) (h1 : 0 ≤ ∑ y ∈ s, K x₁ y * h y) :
    0 ≤ ∑ y ∈ s, K x₂ y * h y := by
  rcases hh with ⟨y₀, hle, hgt⟩
  have hpoint : ∀ y ∈ s, K x₂ y₀ * (K x₁ y * h y) ≤ K x₁ y₀ * (K x₂ y * h y) := by
    intro y _
    rcases le_or_gt y y₀ with hy | hy
    · have hk := hK.2 hx hy
      have hnonpos : h y ≤ 0 := hle y hy
      calc
        K x₂ y₀ * (K x₁ y * h y) = (K x₁ y * K x₂ y₀) * h y := by ring
        _ ≤ (K x₁ y₀ * K x₂ y) * h y := mul_le_mul_of_nonpos_right hk hnonpos
        _ = K x₁ y₀ * (K x₂ y * h y) := by ring
    · have hk : K x₂ y₀ * K x₁ y ≤ K x₂ y * K x₁ y₀ := by linarith [hK.2 hx hy.le]
      have hnonneg : 0 ≤ h y := hgt y hy
      calc
        K x₂ y₀ * (K x₁ y * h y) = (K x₂ y₀ * K x₁ y) * h y := by ring
        _ ≤ (K x₂ y * K x₁ y₀) * h y := mul_le_mul_of_nonneg_right hk hnonneg
        _ = K x₁ y₀ * (K x₂ y * h y) := by ring
  have hsum :
      K x₂ y₀ * (∑ y ∈ s, K x₁ y * h y) ≤ K x₁ y₀ * (∑ y ∈ s, K x₂ y * h y) := by
    simpa only [Finset.mul_sum] using Finset.sum_le_sum hpoint
  have h0 : 0 ≤ K x₁ y₀ * (∑ y ∈ s, K x₂ y * h y) :=
    le_trans (mul_nonneg (hK.1 x₂ y₀) h1) hsum
  exact nonneg_of_mul_nonneg_right h0 (hK_pos x₁ y₀)

/-- **Karlin Single-Crossing Preservation (Integral Form)**:
If `K > 0` is log-supermodular and `h` crosses zero once from below, then
`g(x) = ∫ y, K x y * h y ∂μ` satisfies `0 ≤ g x₁ → 0 ≤ g x₂` for `x₁ ≤ x₂`. -/
theorem lspm_single_crossing_integral {α β : Type*} [Preorder α] [LinearOrder β]
    [MeasurableSpace β] (μ : Measure β) {K : α → β → ℝ} (hK : LogSupermodular K)
    (hK_pos : ∀ x y, 0 < K x y) {h : β → ℝ} (hh : SingleCrossingUp h)
    (h_int : ∀ x, Integrable (fun y => K x y * h y) μ)
    {x₁ x₂ : α} (hx : x₁ ≤ x₂) (h1 : 0 ≤ ∫ y, K x₁ y * h y ∂μ) :
    0 ≤ ∫ y, K x₂ y * h y ∂μ := by
  rcases hh with ⟨y₀, hle, hgt⟩
  have hint1 : Integrable (fun y => K x₂ y₀ * (K x₁ y * h y)) μ :=
    (h_int x₁).const_mul (K x₂ y₀)
  have hint2 : Integrable (fun y => K x₁ y₀ * (K x₂ y * h y)) μ :=
    (h_int x₂).const_mul (K x₁ y₀)
  have hpoint : ∀ y, K x₂ y₀ * (K x₁ y * h y) ≤ K x₁ y₀ * (K x₂ y * h y) := by
    intro y
    rcases le_or_gt y y₀ with hy | hy
    · have hk := hK.2 hx hy
      have hnonpos : h y ≤ 0 := hle y hy
      calc
        K x₂ y₀ * (K x₁ y * h y) = (K x₁ y * K x₂ y₀) * h y := by ring
        _ ≤ (K x₁ y₀ * K x₂ y) * h y := mul_le_mul_of_nonpos_right hk hnonpos
        _ = K x₁ y₀ * (K x₂ y * h y) := by ring
    · have hk : K x₂ y₀ * K x₁ y ≤ K x₂ y * K x₁ y₀ := by linarith [hK.2 hx hy.le]
      have hnonneg : 0 ≤ h y := hgt y hy
      calc
        K x₂ y₀ * (K x₁ y * h y) = (K x₂ y₀ * K x₁ y) * h y := by ring
        _ ≤ (K x₂ y * K x₁ y₀) * h y := mul_le_mul_of_nonneg_right hk hnonneg
        _ = K x₁ y₀ * (K x₂ y * h y) := by ring
  have hint_le :
      K x₂ y₀ * (∫ y, K x₁ y * h y ∂μ) ≤ K x₁ y₀ * (∫ y, K x₂ y * h y ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono hint1 hint2 hpoint
  have h0 : 0 ≤ K x₁ y₀ * (∫ y, K x₂ y * h y ∂μ) :=
    le_trans (mul_nonneg (hK.1 x₂ y₀) h1) hint_le
  exact nonneg_of_mul_nonneg_right h0 (hK_pos x₁ y₀)

/-- **Monotone Conditional Expectation / MLRP Preservation (Finset Sum Form)**:
If `K` is log-supermodular and `h` is nondecreasing, then for `x₁ ≤ x₂`,
`(∑ y ∈ s, K x₁ y * h y) * (∑ y ∈ s, K x₂ y) ≤ (∑ y ∈ s, K x₂ y * h y) * (∑ y ∈ s, K x₁ y)`. -/
theorem lspm_monotone_conditional_expectation_finset {α β : Type*} [Preorder α] [LinearOrder β]
    (s : Finset β) {K : α → β → ℝ} (hK : LogSupermodular K)
    {h : β → ℝ} (hh : Monotone h) {x₁ x₂ : α} (hx : x₁ ≤ x₂) :
    (∑ y ∈ s, K x₁ y * h y) * (∑ y ∈ s, K x₂ y) ≤
      (∑ y ∈ s, K x₂ y * h y) * (∑ y ∈ s, K x₁ y) := by
  rw [← sub_nonneg]
  set Δ : β → β → ℝ := fun y₁ y₂ => K x₂ y₂ * h y₂ * K x₁ y₁ - K x₁ y₁ * h y₁ * K x₂ y₂
  have h1 :
      (∑ y ∈ s, K x₂ y * h y) * (∑ y ∈ s, K x₁ y) -
      (∑ y ∈ s, K x₁ y * h y) * (∑ y ∈ s, K x₂ y) =
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂ := by
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_mul_sum]
    have hs1 : (∑ x ∈ s, ∑ y ∈ s, K x₂ x * h x * K x₁ y) =
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, K x₂ y₂ * h y₂ * K x₁ y₁ := Finset.sum_comm
    rw [hs1]
  have h2 :
      2 * ((∑ y ∈ s, K x₂ y * h y) * (∑ y ∈ s, K x₁ y) -
           (∑ y ∈ s, K x₁ y * h y) * (∑ y ∈ s, K x₂ y)) =
        ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
    calc
      2 * ((∑ y ∈ s, K x₂ y * h y) * (∑ y ∈ s, K x₁ y) -
           (∑ y ∈ s, K x₁ y * h y) * (∑ y ∈ s, K x₂ y))
          = (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂) + (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂) := by
            rw [h1, two_mul]
      _ = (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₁ y₂) + (∑ y₁ ∈ s, ∑ y₂ ∈ s, Δ y₂ y₁) := by
            rw [Finset.sum_comm (s := s) (t := s)]
      _ = ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
            simp_rw [← Finset.sum_add_distrib]
  have hnonneg : 0 ≤ ∑ y₁ ∈ s, ∑ y₂ ∈ s, (Δ y₁ y₂ + Δ y₂ y₁) := by
    refine Finset.sum_nonneg fun y₁ _ => Finset.sum_nonneg fun y₂ _ => ?_
    have hfac : Δ y₁ y₂ + Δ y₂ y₁ =
        (K x₁ y₁ * K x₂ y₂ - K x₁ y₂ * K x₂ y₁) * (h y₂ - h y₁) := by
      simp only [Δ]; ring
    rw [hfac]
    rcases le_total y₁ y₂ with hy | hy
    · exact mul_nonneg (sub_nonneg.mpr (hK.2 hx hy)) (sub_nonneg.mpr (hh hy))
    · refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith [hK.2 hx hy]))
        (sub_nonpos.mpr (by linarith [hh hy]))
  linarith

/-- **Monotone Conditional Expectation / MLRP Preservation (Integral Form)**:
If `K` is log-supermodular and `h` is nondecreasing, then for `x₁ ≤ x₂`,
`(∫ y, K x₁ y * h y ∂μ) * (∫ y, K x₂ y ∂μ) ≤ (∫ y, K x₂ y * h y ∂μ) * (∫ y, K x₁ y ∂μ)`. -/
theorem lspm_monotone_conditional_expectation_integral {α β : Type*} [Preorder α] [LinearOrder β]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] {K : α → β → ℝ} (hK : LogSupermodular K)
    {h : β → ℝ} (hh : Monotone h)
    (h_intK : ∀ x, Integrable (K x) μ)
    (h_intKh : ∀ x, Integrable (fun y => K x y * h y) μ)
    {x₁ x₂ : α} (hx : x₁ ≤ x₂) :
    (∫ y, K x₁ y * h y ∂μ) * (∫ y, K x₂ y ∂μ) ≤
      (∫ y, K x₂ y * h y ∂μ) * (∫ y, K x₁ y ∂μ) := by
  rw [← sub_nonneg]
  set f₁ : β → ℝ := fun y => K x₁ y
  set f₂ : β → ℝ := fun y => K x₂ y
  set g₁ : β → ℝ := fun y => K x₁ y * h y
  set g₂ : β → ℝ := fun y => K x₂ y * h y
  set Δ : β × β → ℝ := fun p => f₁ p.1 * g₂ p.2 - g₁ p.1 * f₂ p.2
  have hΔ_int : Integrable Δ (μ.prod μ) :=
    ((h_intK x₁).mul_prod (h_intKh x₂)).sub ((h_intKh x₁).mul_prod (h_intK x₂))
  have hsub_eq :
      (∫ y, g₂ y ∂μ) * (∫ y, f₁ y ∂μ) - (∫ y, g₁ y ∂μ) * (∫ y, f₂ y ∂μ) =
        ∫ p : β × β, Δ p ∂μ.prod μ := by
    have hp1 : (∫ y, g₂ y ∂μ) * (∫ y, f₁ y ∂μ) = ∫ p : β × β, f₁ p.1 * g₂ p.2 ∂μ.prod μ :=
      by rw [mul_comm, integral_prod_mul]
    have hp2 : (∫ y, g₁ y ∂μ) * (∫ y, f₂ y ∂μ) = ∫ p : β × β, g₁ p.1 * f₂ p.2 ∂μ.prod μ :=
      (integral_prod_mul g₁ f₂).symm
    rw [hp1, hp2, ← integral_sub ((h_intK x₁).mul_prod (h_intKh x₂))
      ((h_intKh x₁).mul_prod (h_intK x₂))]
  have hswap_eq : ∫ p : β × β, Δ p.swap ∂μ.prod μ = ∫ p : β × β, Δ p ∂μ.prod μ := by
    change ∫ p : β × β, (Δ ∘ Prod.swap) p ∂μ.prod μ = _
    exact integral_prod_swap Δ
  have h2 :
      2 * ((∫ y, g₂ y ∂μ) * (∫ y, f₁ y ∂μ) - (∫ y, g₁ y ∂μ) * (∫ y, f₂ y ∂μ)) =
        ∫ p : β × β, (Δ p + Δ p.swap) ∂μ.prod μ := by
    calc
      2 * ((∫ y, g₂ y ∂μ) * (∫ y, f₁ y ∂μ) - (∫ y, g₁ y ∂μ) * (∫ y, f₂ y ∂μ))
          = (∫ p : β × β, Δ p ∂μ.prod μ) + (∫ p : β × β, Δ p.swap ∂μ.prod μ) := by
            rw [hsub_eq, hswap_eq]; ring
      _ = ∫ p : β × β, (Δ p + Δ p.swap) ∂μ.prod μ := by
            simpa only [Function.comp_def] using (integral_add hΔ_int hΔ_int.swap).symm
  have hnonneg : 0 ≤ ∫ p : β × β, (Δ p + Δ p.swap) ∂μ.prod μ := by
    refine integral_nonneg fun p => ?_
    have hfac : Δ p + Δ p.swap =
        (K x₁ p.1 * K x₂ p.2 - K x₁ p.2 * K x₂ p.1) * (h p.2 - h p.1) := by
      simp only [Δ, g₁, g₂, f₁, f₂, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [hfac]
    rcases le_total p.1 p.2 with hy | hy
    · exact mul_nonneg (sub_nonneg.mpr (hK.2 hx hy)) (sub_nonneg.mpr (hh hy))
    · refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by linarith [hK.2 hx hy]))
        (sub_nonpos.mpr (by linarith [hh hy]))
  linarith

/-- **Strong Quasiconcavity / Unimodality from Downward Single-Crossing Derivative**:
Suppose `g : ℝ → ℝ` is continuous on `[lo, hi]`, differentiable on `(lo, hi)` with derivative `g'`,
and at every interior stationary point `y ∈ (lo, hi)` with `g' y = 0`, `g'` switches strictly from
positive to negative. Then:
1. Every superlevel set `{y ∈ [lo, hi] | c ≤ g y}` is order-convex (`OrdConnected`).
2. `g` is quasiconcave on `[lo, hi]`: `min (g y₁) (g y₂) ≤ g y` for `y₁ ≤ y ≤ y₂` in `[lo, hi]`.
3. Any interior stationary point `y₀ ∈ (lo, hi)` is the strict global maximum of `g` on `[lo, hi]`. -/
theorem quasiconcave_of_deriv_single_crossing {lo hi : ℝ} {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc lo hi))
    (hg_deriv : ∀ y ∈ Set.Ioo lo hi, HasDerivAt g (g' y) y)
    (hcross : ∀ y ∈ Set.Ioo lo hi, g' y = 0 →
      ∃ δ > 0, (∀ t ∈ Set.Ioo (y - δ) y, 0 < g' t) ∧ (∀ t ∈ Set.Ioo y (y + δ), g' t < 0)) :
    (∀ c : ℝ, ({y ∈ Set.Icc lo hi | c ≤ g y}).OrdConnected) ∧
    (∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc y₁ y₂,
      min (g y₁) (g y₂) ≤ g y) ∧
    (∀ y₀ ∈ Set.Ioo lo hi, g' y₀ = 0 → ∀ y ∈ Set.Icc lo hi, y ≠ y₀ → g y < g y₀) := by
  have hqc : ∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc y₁ y₂,
      min (g y₁) (g y₂) ≤ g y := by
    intro y₁ hy₁ y₂ hy₂ y hy
    by_contra hlt
    push Not at hlt
    have hy₁₂ : y₁ < y₂ := by
      rcases eq_or_lt_of_le (hy.1.trans hy.2) with h_eq | h_lt
      · have : y = y₁ := le_antisymm (h_eq ▸ hy.2) hy.1
        rw [this] at hlt
        exact absurd (min_le_left (g y₁) (g y₂)) (not_le_of_gt hlt)
      · exact h_lt
    have hsub : Set.Icc y₁ y₂ ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hy₁.1 hy₂.2
    obtain ⟨y_min, hy_min_mem, hy_min_isMin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨y, hy⟩ (hg_cont.mono hsub)
    have hy_min_lt : g y_min < min (g y₁) (g y₂) := (hy_min_isMin hy).trans_lt hlt
    have hy_min_ne1 : y_min ≠ y₁ := by
      intro h_eq; rw [h_eq] at hy_min_lt
      exact absurd (min_le_left (g y₁) (g y₂)) (not_le_of_gt hy_min_lt)
    have hy_min_ne2 : y_min ≠ y₂ := by
      intro h_eq; rw [h_eq] at hy_min_lt
      exact absurd (min_le_right (g y₁) (g y₂)) (not_le_of_gt hy_min_lt)
    have hy_min_int : y_min ∈ Set.Ioo y₁ y₂ :=
      ⟨lt_of_le_of_ne hy_min_mem.1 (Ne.symm hy_min_ne1),
       lt_of_le_of_ne hy_min_mem.2 hy_min_ne2⟩
    have hy_min_lo_hi : y_min ∈ Set.Ioo lo hi :=
      ⟨hy₁.1.trans_lt hy_min_int.1, hy_min_int.2.trans_le hy₂.2⟩
    have hderiv0 : g' y_min = 0 :=
      (hy_min_isMin.isLocalMin (Icc_mem_nhds hy_min_int.1 hy_min_int.2)).hasDerivAt_eq_zero
        (hg_deriv y_min hy_min_lo_hi)
    obtain ⟨δ, hδ, _, hneg⟩ := hcross y_min hy_min_lo_hi hderiv0
    set t := min (y_min + δ / 2) y₂
    have ht_gt : y_min < t := lt_min (by linarith) hy_min_int.2
    have ht_lt_δ : t < y_min + δ := (min_le_left _ _).trans_lt (by linarith)
    have ht_le_y₂ : t ≤ y₂ := min_le_right _ _
    have ht_mem : t ∈ Set.Icc y₁ y₂ := ⟨hy_min_mem.1.trans ht_gt.le, ht_le_y₂⟩
    have hcont_seg : ContinuousOn g (Set.Icc y_min t) :=
      hg_cont.mono (Set.Icc_subset_Icc (hy₁.1.trans hy_min_mem.1) (ht_le_y₂.trans hy₂.2))
    have hderiv_seg : ∀ z ∈ Set.Ioo y_min t, HasDerivAt g (g' z) z := by
      intro z hz
      exact hg_deriv z ⟨hy_min_lo_hi.1.trans hz.1, (hz.2.trans_le ht_le_y₂).trans_le hy₂.2⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' ht_gt hcont_seg hderiv_seg
    have hξ_neg : g' ξ < 0 := hneg ξ ⟨hξ_mem.1, hξ_mem.2.trans ht_lt_δ⟩
    have hsl_nonneg : 0 ≤ (g t - g y_min) / (t - y_min) :=
      div_nonneg (sub_nonneg.mpr (hy_min_isMin ht_mem)) (sub_pos.mpr ht_gt).le
    linarith
  refine ⟨?_, hqc, ?_⟩
  · intro c
    rw [Set.ordConnected_iff]
    rintro y₁ ⟨hy₁, hc₁⟩ y₂ ⟨hy₂, hc₂⟩ hy₁₂ y hy
    refine ⟨⟨hy₁.1.trans hy.1, hy.2.trans hy₂.2⟩, ?_⟩
    exact (le_min hc₁ hc₂).trans (hqc y₁ hy₁ y₂ hy₂ y hy)
  · intro y₀ hy₀ hg'0 y hy hne
    have hno_other_zero : ∀ z ∈ Set.Ioo lo hi, g' z = 0 → z = y₀ := by
      intro z hz hgz
      by_contra hzne
      rcases lt_or_gt_of_ne hzne with hlt | hgt
      · obtain ⟨δz, hδz, _, hnegz⟩ := hcross z hz hgz
        obtain ⟨δ0, hδ0, hpos0, _⟩ := hcross y₀ hy₀ hg'0
        have hsub : Set.Icc z y₀ ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hz.1.le hy₀.2.le
        obtain ⟨m, hm_mem, hm_min⟩ :=
          isCompact_Icc.exists_isMinOn ⟨z, ⟨le_rfl, hlt.le⟩⟩ (hg_cont.mono hsub)
        have hm_ne_z : m ≠ z := by
          intro heq
          set t := min (z + δz / 2) y₀
          have htz : z < t := lt_min (by linarith) hlt
          have hcont_seg : ContinuousOn g (Set.Icc z t) :=
            hg_cont.mono (Set.Icc_subset_Icc hz.1.le ((min_le_right _ _).trans hy₀.2.le))
          have hderiv_seg : ∀ w ∈ Set.Ioo z t, HasDerivAt g (g' w) w := fun w hw =>
            hg_deriv w ⟨hz.1.trans hw.1, (hw.2.trans_le (min_le_right _ _)).trans hy₀.2⟩
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' htz hcont_seg hderiv_seg
          have hξ_neg : g' ξ < 0 :=
            hnegz ξ ⟨hξ.1, by linarith [hξ.2, min_le_left (z + δz / 2) y₀]⟩
          have hm_le : g z ≤ g t := by rw [← heq]; exact hm_min ⟨htz.le, min_le_right _ _⟩
          have : 0 ≤ (g t - g z) / (t - z) := div_nonneg (sub_nonneg.mpr hm_le) (sub_pos.mpr htz).le
          linarith
        have hm_ne_y0 : m ≠ y₀ := by
          intro heq
          set t := max (y₀ - δ0 / 2) z
          have hty : t < y₀ := max_lt (by linarith) hlt
          have hcont_seg : ContinuousOn g (Set.Icc t y₀) :=
            hg_cont.mono (Set.Icc_subset_Icc (hz.1.le.trans (le_max_right _ _)) hy₀.2.le)
          have hderiv_seg : ∀ w ∈ Set.Ioo t y₀, HasDerivAt g (g' w) w := fun w hw =>
            hg_deriv w ⟨hz.1.trans_le ((le_max_right _ _).trans hw.1.le), hw.2.trans hy₀.2⟩
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hty hcont_seg hderiv_seg
          have hξ_pos : 0 < g' ξ :=
            hpos0 ξ ⟨by linarith [hξ.1, le_max_left (y₀ - δ0 / 2) z], hξ.2⟩
          have hm_le : g y₀ ≤ g t := by rw [← heq]; exact hm_min ⟨le_max_right _ _, hty.le⟩
          have : (g y₀ - g t) / (y₀ - t) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm_le) (sub_pos.mpr hty).le
          linarith
        have hm_int : m ∈ Set.Ioo z y₀ :=
          ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hm_ne_z), lt_of_le_of_ne hm_mem.2 hm_ne_y0⟩
        have hm_lo_hi : m ∈ Set.Ioo lo hi := ⟨hz.1.trans hm_int.1, hm_int.2.trans hy₀.2⟩
        have hgm0 : g' m = 0 :=
          (hm_min.isLocalMin (Icc_mem_nhds hm_int.1 hm_int.2)).hasDerivAt_eq_zero
            (hg_deriv m hm_lo_hi)
        obtain ⟨δm, hδm, _, hnegm⟩ := hcross m hm_lo_hi hgm0
        set t := min (m + δm / 2) y₀
        have htm : m < t := lt_min (by linarith) hm_int.2
        have hcont_seg : ContinuousOn g (Set.Icc m t) :=
          hg_cont.mono (Set.Icc_subset_Icc (hz.1.le.trans hm_mem.1) ((min_le_right _ _).trans hy₀.2.le))
        have hderiv_seg : ∀ w ∈ Set.Ioo m t, HasDerivAt g (g' w) w := fun w hw =>
          hg_deriv w ⟨hm_lo_hi.1.trans hw.1, (hw.2.trans_le (min_le_right _ _)).trans hy₀.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' htm hcont_seg hderiv_seg
        have hξ_neg : g' ξ < 0 :=
          hnegm ξ ⟨hξ.1, by linarith [hξ.2, min_le_left (m + δm / 2) y₀]⟩
        have hm_le : g m ≤ g t := hm_min ⟨hm_mem.1.trans htm.le, min_le_right _ _⟩
        have : 0 ≤ (g t - g m) / (t - m) := div_nonneg (sub_nonneg.mpr hm_le) (sub_pos.mpr htm).le
        linarith
      · obtain ⟨δ0, hδ0, _, hneg0⟩ := hcross y₀ hy₀ hg'0
        obtain ⟨δz, hδz, hposz, _⟩ := hcross z hz hgz
        have hsub : Set.Icc y₀ z ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hy₀.1.le hz.2.le
        obtain ⟨m, hm_mem, hm_min⟩ :=
          isCompact_Icc.exists_isMinOn ⟨y₀, ⟨le_rfl, hgt.le⟩⟩ (hg_cont.mono hsub)
        have hm_ne_y0 : m ≠ y₀ := by
          intro heq
          set t := min (y₀ + δ0 / 2) z
          have hty : y₀ < t := lt_min (by linarith) hgt
          have hcont_seg : ContinuousOn g (Set.Icc y₀ t) :=
            hg_cont.mono (Set.Icc_subset_Icc hy₀.1.le ((min_le_right _ _).trans hz.2.le))
          have hderiv_seg : ∀ w ∈ Set.Ioo y₀ t, HasDerivAt g (g' w) w := fun w hw =>
            hg_deriv w ⟨hy₀.1.trans hw.1, (hw.2.trans_le (min_le_right _ _)).trans hz.2⟩
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hty hcont_seg hderiv_seg
          have hξ_neg : g' ξ < 0 :=
            hneg0 ξ ⟨hξ.1, by linarith [hξ.2, min_le_left (y₀ + δ0 / 2) z]⟩
          have hm_le : g y₀ ≤ g t := by rw [← heq]; exact hm_min ⟨hty.le, min_le_right _ _⟩
          have : 0 ≤ (g t - g y₀) / (t - y₀) := div_nonneg (sub_nonneg.mpr hm_le) (sub_pos.mpr hty).le
          linarith
        have hm_ne_z : m ≠ z := by
          intro heq
          set t := max (z - δz / 2) y₀
          have htz : t < z := max_lt (by linarith) hgt
          have hcont_seg : ContinuousOn g (Set.Icc t z) :=
            hg_cont.mono (Set.Icc_subset_Icc (hy₀.1.le.trans (le_max_right _ _)) hz.2.le)
          have hderiv_seg : ∀ w ∈ Set.Ioo t z, HasDerivAt g (g' w) w := fun w hw =>
            hg_deriv w ⟨hy₀.1.trans_le ((le_max_right _ _).trans hw.1.le), hw.2.trans hz.2⟩
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' htz hcont_seg hderiv_seg
          have hξ_pos : 0 < g' ξ :=
            hposz ξ ⟨by linarith [hξ.1, le_max_left (z - δz / 2) y₀], hξ.2⟩
          have hm_le : g z ≤ g t := by rw [← heq]; exact hm_min ⟨le_max_right _ _, htz.le⟩
          have : (g z - g t) / (z - t) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm_le) (sub_pos.mpr htz).le
          linarith
        have hm_int : m ∈ Set.Ioo y₀ z :=
          ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hm_ne_y0), lt_of_le_of_ne hm_mem.2 hm_ne_z⟩
        have hm_lo_hi : m ∈ Set.Ioo lo hi := ⟨hy₀.1.trans hm_int.1, hm_int.2.trans hz.2⟩
        have hgm0 : g' m = 0 :=
          (hm_min.isLocalMin (Icc_mem_nhds hm_int.1 hm_int.2)).hasDerivAt_eq_zero
            (hg_deriv m hm_lo_hi)
        obtain ⟨δm, hδm, _, hnegm⟩ := hcross m hm_lo_hi hgm0
        set t := min (m + δm / 2) z
        have htm : m < t := lt_min (by linarith) hm_int.2
        have hcont_seg : ContinuousOn g (Set.Icc m t) :=
          hg_cont.mono (Set.Icc_subset_Icc (hy₀.1.le.trans hm_mem.1) ((min_le_right _ _).trans hz.2.le))
        have hderiv_seg : ∀ w ∈ Set.Ioo m t, HasDerivAt g (g' w) w := fun w hw =>
          hg_deriv w ⟨hm_lo_hi.1.trans hw.1, (hw.2.trans_le (min_le_right _ _)).trans hz.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' htm hcont_seg hderiv_seg
        have hξ_neg : g' ξ < 0 :=
          hnegm ξ ⟨hξ.1, by linarith [hξ.2, min_le_left (m + δm / 2) z]⟩
        have hm_le : g m ≤ g t := hm_min ⟨hm_mem.1.trans htm.le, min_le_right _ _⟩
        have : 0 ≤ (g t - g m) / (t - m) := div_nonneg (sub_nonneg.mpr hm_le) (sub_pos.mpr htm).le
        linarith
    obtain ⟨δ0, hδ0, hpos0, hneg0⟩ := hcross y₀ hy₀ hg'0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsign : ∀ z ∈ Set.Ioo lo y₀, 0 < g' z := by
        intro z hz
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with hz0 | hzneg
        · exact absurd (hno_other_zero z ⟨hz.1, hz.2.trans hy₀.2⟩ hz0) hz.2.ne
        · have hsub : Set.Icc z y₀ ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hz.1.le hy₀.2.le
          obtain ⟨m, hm_mem, hm_min⟩ :=
            isCompact_Icc.exists_isMinOn ⟨z, ⟨le_rfl, hz.2.le⟩⟩ (hg_cont.mono hsub)
          have hm_ne_z : m ≠ z := by
            intro heq
            have hlt_right : ∀ᶠ w in 𝓝[>] z, g w < g z := by
              have hdt := (hasDerivAt_iff_tendsto_slope.mp
                (hg_deriv z ⟨hz.1, hz.2.trans hy₀.2⟩)).mono_left
                  (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
              filter_upwards [hdt (Iio_mem_nhds hzneg), self_mem_nhdsWithin] with w hw hzw
              have hdiv : (g w - g z) / (w - z) < 0 := by simpa [slope_def_field] using hw
              have hsub_pos : 0 < w - z := sub_pos.mpr hzw
              rw [div_lt_iff₀ hsub_pos, zero_mul] at hdiv
              linarith
            obtain ⟨w, hwg, hwz, hwy⟩ := (hlt_right.and (Ioc_mem_nhdsGT hz.2)).exists
            have : g z ≤ g w := by rw [← heq]; exact hm_min ⟨hwz.le, hwy⟩
            linarith
          have hm_ne_y0 : m ≠ y₀ := by
            intro heq
            set t := max (y₀ - δ0 / 2) z
            have hty : t < y₀ := max_lt (by linarith) hz.2
            have hcont_seg : ContinuousOn g (Set.Icc t y₀) :=
              hg_cont.mono (Set.Icc_subset_Icc (hz.1.le.trans (le_max_right _ _)) hy₀.2.le)
            have hderiv_seg : ∀ w ∈ Set.Ioo t y₀, HasDerivAt g (g' w) w := fun w hw =>
              hg_deriv w ⟨hz.1.trans_le ((le_max_right _ _).trans hw.1.le), hw.2.trans hy₀.2⟩
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hty hcont_seg hderiv_seg
            have hξ_pos : 0 < g' ξ :=
              hpos0 ξ ⟨by linarith [hξ.1, le_max_left (y₀ - δ0 / 2) z], hξ.2⟩
            have hm_le : g y₀ ≤ g t := by rw [← heq]; exact hm_min ⟨le_max_right _ _, hty.le⟩
            have : (g y₀ - g t) / (y₀ - t) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm_le) (sub_pos.mpr hty).le
            linarith
          have hm_int : m ∈ Set.Ioo z y₀ :=
            ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hm_ne_z), lt_of_le_of_ne hm_mem.2 hm_ne_y0⟩
          have hgm0 : g' m = 0 :=
            (hm_min.isLocalMin (Icc_mem_nhds hm_int.1 hm_int.2)).hasDerivAt_eq_zero
              (hg_deriv m ⟨hz.1.trans hm_int.1, hm_int.2.trans hy₀.2⟩)
          exact absurd (hno_other_zero m ⟨hz.1.trans hm_int.1, hm_int.2.trans hy₀.2⟩ hgm0)
            hm_int.2.ne
      have hcont_seg : ContinuousOn g (Set.Icc y y₀) :=
        hg_cont.mono (Set.Icc_subset_Icc hy.1 hy₀.2.le)
      have hderiv_seg : ∀ w ∈ Set.Ioo y y₀, HasDerivAt g (g' w) w := fun w hw =>
        hg_deriv w ⟨hy.1.trans_lt hw.1, hw.2.trans hy₀.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont_seg hderiv_seg
      have hξ_pos : 0 < g' ξ := hsign ξ ⟨hy.1.trans_lt hξ.1, hξ.2⟩
      have hsub_pos : 0 < y₀ - y := sub_pos.mpr hlt
      rw [hslope, lt_div_iff₀ hsub_pos, zero_mul] at hξ_pos
      linarith
    · have hsign : ∀ z ∈ Set.Ioo y₀ hi, g' z < 0 := by
        intro z hz
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with hz0 | hzpos
        · exact absurd (hno_other_zero z ⟨hy₀.1.trans hz.1, hz.2⟩ hz0.symm) hz.1.ne'
        · have hsub : Set.Icc y₀ z ⊆ Set.Icc lo hi := Set.Icc_subset_Icc hy₀.1.le hz.2.le
          obtain ⟨m, hm_mem, hm_min⟩ :=
            isCompact_Icc.exists_isMinOn ⟨y₀, ⟨le_rfl, hz.1.le⟩⟩ (hg_cont.mono hsub)
          have hm_ne_y0 : m ≠ y₀ := by
            intro heq
            set t := min (y₀ + δ0 / 2) z
            have hty : y₀ < t := lt_min (by linarith) hz.1
            have hcont_seg : ContinuousOn g (Set.Icc y₀ t) :=
              hg_cont.mono (Set.Icc_subset_Icc hy₀.1.le ((min_le_right _ _).trans hz.2.le))
            have hderiv_seg : ∀ w ∈ Set.Ioo y₀ t, HasDerivAt g (g' w) w := fun w hw =>
              hg_deriv w ⟨hy₀.1.trans hw.1, (hw.2.trans_le (min_le_right _ _)).trans hz.2⟩
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hty hcont_seg hderiv_seg
            have hξ_neg : g' ξ < 0 :=
              hneg0 ξ ⟨hξ.1, by linarith [hξ.2, min_le_left (y₀ + δ0 / 2) z]⟩
            have hm_le : g y₀ ≤ g t := by rw [← heq]; exact hm_min ⟨hty.le, min_le_right _ _⟩
            have : 0 ≤ (g t - g y₀) / (t - y₀) :=
              div_nonneg (sub_nonneg.mpr hm_le) (sub_pos.mpr hty).le
            linarith
          have hm_ne_z : m ≠ z := by
            intro heq
            have hlt_left : ∀ᶠ w in 𝓝[<] z, g w < g z := by
              have hdt := (hasDerivAt_iff_tendsto_slope.mp
                (hg_deriv z ⟨hy₀.1.trans hz.1, hz.2⟩)).mono_left
                  (nhdsWithin_mono _ (fun _ h => ne_of_lt h))
              filter_upwards [hdt (Ioi_mem_nhds hzpos), self_mem_nhdsWithin] with w hw hwz
              have hdiv : 0 < (g w - g z) / (w - z) := by simpa [slope_def_field] using hw
              have hsub_pos : 0 < z - w := sub_pos.mpr hwz
              have hdiv' : 0 < (g z - g w) / (z - w) := by
                rw [← neg_div_neg_eq, neg_sub, neg_sub]
                exact hdiv
              rw [lt_div_iff₀ hsub_pos, zero_mul] at hdiv'
              linarith
            obtain ⟨w, hwg, hwy, hwz⟩ := (hlt_left.and (Ico_mem_nhdsLT hz.1)).exists
            have : g z ≤ g w := by rw [← heq]; exact hm_min ⟨hwy, hwz.le⟩
            linarith
          have hm_int : m ∈ Set.Ioo y₀ z :=
            ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hm_ne_y0), lt_of_le_of_ne hm_mem.2 hm_ne_z⟩
          have hgm0 : g' m = 0 :=
            (hm_min.isLocalMin (Icc_mem_nhds hm_int.1 hm_int.2)).hasDerivAt_eq_zero
              (hg_deriv m ⟨hy₀.1.trans hm_int.1, hm_int.2.trans hz.2⟩)
          exact absurd (hno_other_zero m ⟨hy₀.1.trans hm_int.1, hm_int.2.trans hz.2⟩ hgm0)
            hm_int.1.ne'
      have hcont_seg : ContinuousOn g (Set.Icc y₀ y) :=
        hg_cont.mono (Set.Icc_subset_Icc hy₀.1.le hy.2)
      have hderiv_seg : ∀ w ∈ Set.Ioo y₀ y, HasDerivAt g (g' w) w := fun w hw =>
        hg_deriv w ⟨hy₀.1.trans hw.1, hw.2.trans_le hy.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont_seg hderiv_seg
      have hξ_neg : g' ξ < 0 := hsign ξ ⟨hξ.1, hξ.2.trans_le hy.2⟩
      have hsub_pos : 0 < y - y₀ := sub_pos.mpr hgt
      rw [hslope, div_lt_iff₀ hsub_pos, zero_mul] at hξ_neg
      linarith

end SingleCrossingAndUnimodality

end ShimerSmithAssortativeSearch
