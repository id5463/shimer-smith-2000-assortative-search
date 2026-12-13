/-
Copyright (c) 2026 Formalization of Shimer & Smith (2000). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShimerSmithAssortativeSearch.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shimer & Smith (2000): Existence and Uniqueness of Search Equilibrium

This module formalizes Lemma 1 (existence, uniqueness, and regularity of the Bellman value
function `W_μ`) for Shimer & Smith (2000):
* **Lemma 1 (`bellman_value_exists_unique`)**: For any finite measure `μ` on a compact type
  interval `[lo, hi]` and continuous production `f`, the implicit Bellman resolvent operator
  `Φ` is an unconditional strict contraction with Lipschitz constant
  `K = (κ * μ([lo, hi])) / (r + κ * μ([lo, hi])) < 1`. This yields existence, uniqueness among
  bounded measurable value functions, nonnegativity, upper bound, monotonicity, and explicit
  Lipschitz continuity of `W_μ`.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal BoundedContinuousFunction

namespace ShimerSmithAssortativeSearch

/-! ### Auxiliary Inequalities, Clamping, and Integral Rewrites -/

section AuxInequalities

private theorem max_sub_max_le_max_sub (a b : ℝ) :
    max a 0 - max b 0 ≤ max (a - b) 0 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [max_eq_left ha, max_eq_left hb]; exact le_max_left _ _
  · have hb' : b ≤ 0 := le_of_lt (not_le.mp hb)
    rw [max_eq_left ha, max_eq_right hb', sub_zero]
    exact le_max_of_le_left (by linarith)
  · have ha' : a ≤ 0 := le_of_lt (not_le.mp ha)
    rw [max_eq_right ha', max_eq_left hb, zero_sub]
    exact le_trans (neg_nonpos.mpr hb) (le_max_right _ _)
  · have ha' : a ≤ 0 := le_of_lt (not_le.mp ha)
    have hb' : b ≤ 0 := le_of_lt (not_le.mp hb)
    rw [max_eq_right ha', max_eq_right hb', sub_self]
    exact le_max_right _ _

private theorem max_sub_antitone_bound {a z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    0 ≤ max (a - z₁) 0 - max (a - z₂) 0 ∧
      max (a - z₁) 0 - max (a - z₂) 0 ≤ z₂ - z₁ := by
  constructor
  · have hle : a - z₂ ≤ a - z₁ := by linarith
    exact sub_nonneg.mpr (max_le_max hle le_rfl)
  · calc
      max (a - z₁) 0 - max (a - z₂) 0
          ≤ max ((a - z₁) - (a - z₂)) 0 := max_sub_max_le_max_sub (a - z₁) (a - z₂)
      _ = max (z₂ - z₁) 0 := by ring_nf
      _ = z₂ - z₁ := max_eq_left (sub_nonneg.mpr hz)

/-- Clamp a real number onto `Set.Icc lo hi`. -/
noncomputable def clampIcc (lo hi x : ℝ) : ℝ :=
  max lo (min hi x)

theorem clampIcc_mem {lo hi : ℝ} (hlo : lo ≤ hi) (x : ℝ) :
    clampIcc lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le hlo (min_le_left _ _)⟩

theorem clampIcc_eq_self {lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    clampIcc lo hi x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

theorem continuous_clampIcc (lo hi : ℝ) : Continuous (clampIcc lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Extend a function on `↥(Set.Icc lo hi)` continuously to `ℝ` via clamping. -/
noncomputable def extendIcc {lo hi : ℝ} (hlo : lo ≤ hi)
    (W : ↥(Set.Icc lo hi) → ℝ) (x : ℝ) : ℝ :=
  W ⟨clampIcc lo hi x, clampIcc_mem hlo x⟩

theorem extendIcc_eq {lo hi : ℝ} (hlo : lo ≤ hi) (W : ↥(Set.Icc lo hi) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    extendIcc hlo W x = W ⟨x, hx⟩ := by
  simp only [extendIcc]
  congr 1
  exact Subtype.ext (clampIcc_eq_self hx)

theorem continuous_extendIcc {lo hi : ℝ} (hlo : lo ≤ hi)
    {W : ↥(Set.Icc lo hi) → ℝ} (hW : Continuous W) :
    Continuous (extendIcc hlo W) := by
  refine hW.comp ?_
  exact (continuous_clampIcc lo hi).subtype_mk (clampIcc_mem hlo)

theorem measurableSet_matchingSection_inter_Icc {lo hi : ℝ} (hlo : lo ≤ hi)
    {f : ℝ → ℝ → ℝ} (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    {W : ℝ → ℝ} (hW_meas : Measurable W) {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    MeasurableSet (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) := by
  have hsub :
      matchingSection (matchingSet f W) x ∩ Set.Icc lo hi =
        Set.Icc lo hi ∩ (fun y => f x (clampIcc lo hi y) - W x - W y) ⁻¹' Set.Ici 0 := by
    ext y
    by_cases hy : y ∈ Set.Icc lo hi
    · simp [mem_matchingSection, mem_matchingSet, surplus, hy, clampIcc_eq_self hy, and_comm]
    · simp [hy]
  rw [hsub]
  have hfx_cont : Continuous (fun y => f x (clampIcc lo hi y)) :=
    hf_cont.comp_continuous (continuous_const.prodMk (continuous_clampIcc lo hi))
      fun y => ⟨hx, clampIcc_mem hlo y⟩
  exact measurableSet_Icc.inter
    (measurableSet_Ici.preimage ((hfx_cont.measurable.sub measurable_const).sub hW_meas))

/-- Pointwise rewrite of the surplus over the matching section as `max (f x y - W y - W x) 0`
over the domain `D`. -/
theorem setIntegral_matchingSection_surplus_eq_max {f : ℝ → ℝ → ℝ} {W : ℝ → ℝ}
    {μ : Measure ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    {x : ℝ} (hM : MeasurableSet (matchingSection (matchingSet f W) x ∩ D)) :
    ∫ y in matchingSection (matchingSet f W) x ∩ D, surplus f W x y ∂μ =
      ∫ y in D, max (f x y - W y - W x) 0 ∂μ := by
  have h1 :
      ∫ y in matchingSection (matchingSet f W) x ∩ D, surplus f W x y ∂μ =
        ∫ y in D, (matchingSection (matchingSet f W) x ∩ D).indicator (surplus f W x) y ∂μ := by
    rw [setIntegral_indicator hM, Set.inter_comm D, Set.inter_assoc, Set.inter_self]
  have hind :
      ∀ y ∈ D, (matchingSection (matchingSet f W) x ∩ D).indicator (surplus f W x) y =
        max (f x y - W y - W x) 0 := by
    intro y hyD
    by_cases hy : 0 ≤ f x y - W x - W y
    · have hmem : y ∈ matchingSection (matchingSet f W) x ∩ D :=
        ⟨by simpa [mem_matchingSection, mem_matchingSet, surplus] using hy, hyD⟩
      rw [Set.indicator_of_mem hmem]
      have hmax : f x y - W y - W x = surplus f W x y := by simp only [surplus]; ring
      rw [hmax, max_eq_left]
      simpa [surplus] using hy
    · have hnot : y ∉ matchingSection (matchingSet f W) x ∩ D := by
        intro hmem
        exact hy (by simpa [mem_matchingSection, mem_matchingSet, surplus] using hmem.1)
      rw [Set.indicator_of_notMem hnot]
      have hle : f x y - W y - W x ≤ 0 := by linarith
      exact (max_eq_right hle).symm
  rw [h1]
  exact setIntegral_congr_fun hD hind

private theorem measure_ne_top_of_finite_restrict {μ : Measure ℝ} {D : Set ℝ}
    [IsFiniteMeasure (μ.restrict D)] : μ D ≠ ⊤ := by
  simpa [Measure.restrict_apply_univ] using (measure_lt_top (μ.restrict D) univ).ne

theorem continuousOn_Icc_integrableOn {μ : Measure ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))] {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc lo hi)) :
    IntegrableOn g (Set.Icc lo hi) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (integrableOn_const (C := C) (hs := measure_ne_top_of_finite_restrict)).mono'
    (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => hC y hy)

end AuxInequalities

/-! ### Lemma 1: Bellman Value Function Existence, Uniqueness, and Properties -/

section BellmanExistence

/-- Gap function `z ↦ r * z - κ * ∫ y in D, max (h y - z) 0 ∂μ` whose unique root defines the
Bellman resolvent at a point. -/
noncomputable def bellmanGap (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  p.r * z - p.kappa * ∫ y in D, max (h y - z) 0 ∂μ

theorem integrableOn_max_sub {μ : Measure ℝ} {D : Set ℝ} [IsFiniteMeasure (μ.restrict D)]
    {h : ℝ → ℝ} (hh : IntegrableOn h D μ) (z : ℝ) :
    IntegrableOn (fun y => max (h y - z) 0) D μ := by
  have hae : AEStronglyMeasurable (fun y => max (h y - z) 0) (μ.restrict D) :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      hh.aestronglyMeasurable
  have hdom : IntegrableOn (fun y => |h y| + |z|) D μ :=
    hh.abs.add (integrableOn_const (C := |z|) (hs := measure_ne_top_of_finite_restrict))
  refine hdom.mono' hae (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity)

theorem bellmanGap_zero_nonpos (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ) (h : ℝ → ℝ) :
    bellmanGap p μ D h 0 ≤ 0 := by
  unfold bellmanGap
  rw [mul_zero, zero_sub]
  have hint : 0 ≤ ∫ y in D, max (h y - 0) 0 ∂μ :=
    integral_nonneg (fun _ => le_max_right _ _)
  exact neg_nonpos.mpr (mul_nonneg p.kappa_pos.le hint)

theorem bellmanGap_upper_nonneg (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h : ℝ → ℝ} (hh : IntegrableOn h D μ) :
    0 ≤ bellmanGap p μ D h ((p.kappa / p.r) * ∫ y in D, max (h y) 0 ∂μ) := by
  set B : ℝ := (p.kappa / p.r) * ∫ y in D, max (h y) 0 ∂μ
  have h0 : IntegrableOn (fun y => max (h y) 0) D μ := by
    simpa only [sub_zero] using integrableOn_max_sub hh 0
  have hint_le : ∫ y in D, max (h y - B) 0 ∂μ ≤ ∫ y in D, max (h y) 0 ∂μ := by
    have hB_nonneg : 0 ≤ B :=
      mul_nonneg (div_pos p.kappa_pos p.hr).le (integral_nonneg fun _ => le_max_right _ _)
    exact integral_mono (integrableOn_max_sub hh B) h0 (fun y => max_le_max (by linarith) le_rfl)
  unfold bellmanGap
  have hrB : p.r * B = p.kappa * ∫ y in D, max (h y) 0 ∂μ := by
    simp only [B]; field_simp [p.hr.ne']
  rw [hrB]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hint_le p.kappa_pos.le)

theorem bellmanGap_diff_bounds (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h : ℝ → ℝ} (hh : IntegrableOn h D μ)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    p.r * (z₂ - z₁) ≤ bellmanGap p μ D h z₂ - bellmanGap p μ D h z₁ ∧
      bellmanGap p μ D h z₂ - bellmanGap p μ D h z₁ ≤
        (p.r + p.kappa * μ.real D) * (z₂ - z₁) := by
  have hint1 := integrableOn_max_sub hh z₁
  have hint2 := integrableOn_max_sub hh z₂
  have hsub_eq :
      bellmanGap p μ D h z₂ - bellmanGap p μ D h z₁ =
        p.r * (z₂ - z₁) + p.kappa * ∫ y in D, (max (h y - z₁) 0 - max (h y - z₂) 0) ∂μ := by
    unfold bellmanGap
    rw [integral_sub hint1 hint2]
    ring
  have hI_nonneg : 0 ≤ ∫ y in D, (max (h y - z₁) 0 - max (h y - z₂) 0) ∂μ :=
    integral_nonneg (fun _ => (max_sub_antitone_bound hz).1)
  have hI_upper :
      ∫ y in D, (max (h y - z₁) 0 - max (h y - z₂) 0) ∂μ ≤ μ.real D * (z₂ - z₁) := by
    calc
      ∫ y in D, (max (h y - z₁) 0 - max (h y - z₂) 0) ∂μ
          ≤ ∫ _ in D, (z₂ - z₁) ∂μ := by
            refine integral_mono (hint1.sub hint2)
              (integrableOn_const (C := z₂ - z₁) (hs := measure_ne_top_of_finite_restrict))
              (fun _ => (max_sub_antitone_bound hz).2)
      _ = μ.real D * (z₂ - z₁) := by
            rw [setIntegral_const, smul_eq_mul]
  rw [hsub_eq]
  constructor
  · linarith [mul_nonneg p.kappa_pos.le hI_nonneg]
  · nlinarith [p.kappa_pos.le]

theorem bellmanGap_strictMono (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h : ℝ → ℝ} (hh : IntegrableOn h D μ) :
    StrictMono (bellmanGap p μ D h) := by
  intro z₁ z₂ hz
  have hdiff := (bellmanGap_diff_bounds p μ D hh hz.le).1
  have hpos : 0 < p.r * (z₂ - z₁) := mul_pos p.hr (sub_pos.mpr hz)
  linarith

theorem bellmanGap_continuous (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h : ℝ → ℝ} (hh : IntegrableOn h D μ) :
    Continuous (bellmanGap p μ D h) := by
  have hr := p.hr
  have hκ := p.kappa_pos
  let L : ℝ≥0 := ⟨p.r + p.kappa * μ.real D, by positivity⟩
  refine LipschitzWith.continuous (K := L) (LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_)
  rcases le_total z₁ z₂ with hz | hz
  · have hbounds := bellmanGap_diff_bounds p μ D hh hz
    have hnonneg : 0 ≤ bellmanGap p μ D h z₂ - bellmanGap p μ D h z₁ :=
      le_trans (mul_nonneg p.hr.le (sub_nonneg.mpr hz)) hbounds.1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnonneg, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hz)]
    exact hbounds.2
  · have hbounds := bellmanGap_diff_bounds p μ D hh hz
    have hnonneg : 0 ≤ bellmanGap p μ D h z₁ - bellmanGap p μ D h z₂ :=
      le_trans (mul_nonneg p.hr.le (sub_nonneg.mpr hz)) hbounds.1
    rw [Real.dist_eq, abs_of_nonneg hnonneg, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz)]
    exact hbounds.2

theorem bellmanGap_exists_unique (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h : ℝ → ℝ} (hh : IntegrableOn h D μ) :
    ∃! z : ℝ, 0 ≤ z ∧ bellmanGap p μ D h z = 0 := by
  set B : ℝ := (p.kappa / p.r) * ∫ y in D, max (h y) 0 ∂μ
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (div_pos p.kappa_pos p.hr).le (integral_nonneg fun _ => le_max_right _ _)
  have hivt := intermediate_value_Icc hB_nonneg (bellmanGap_continuous p μ D hh).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (bellmanGap p μ D h 0) (bellmanGap p μ D h B) :=
    ⟨bellmanGap_zero_nonpos p μ D h, bellmanGap_upper_nonneg p μ D hh⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := hivt h0_mem
  refine ⟨z, ⟨hz_mem.1, hz_eq⟩, fun z' hz' => ?_⟩
  exact (bellmanGap_strictMono p μ D hh).injective (hz'.2.trans hz_eq.symm)

/-- The unique nonnegative scalar `z` solving `r * z = κ * ∫ y in D, max (h y - z) 0 ∂μ`. -/
noncomputable def bellmanResolventScalar (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] (h : ℝ → ℝ) (hh : IntegrableOn h D μ) : ℝ :=
  Classical.choose (bellmanGap_exists_unique p μ D hh).exists

theorem bellmanResolventScalar_spec (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h : ℝ → ℝ} (hh : IntegrableOn h D μ) :
    0 ≤ bellmanResolventScalar p μ D h hh ∧
      bellmanGap p μ D h (bellmanResolventScalar p μ D h hh) = 0 :=
  Classical.choose_spec (bellmanGap_exists_unique p μ D hh).exists

/-- Contraction constant `κ * μ(D) / (r + κ * μ(D))` for the Bellman resolvent operator. -/
noncomputable def bellmanContractionCoeff (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ) : ℝ :=
  p.kappa * μ.real D / (p.r + p.kappa * μ.real D)

theorem bellmanContractionCoeff_nonneg (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ) :
    0 ≤ bellmanContractionCoeff p μ D := by
  unfold bellmanContractionCoeff
  have hr := p.hr
  have hκ := p.kappa_pos
  positivity

theorem bellmanContractionCoeff_lt_one (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ) :
    bellmanContractionCoeff p μ D < 1 := by
  unfold bellmanContractionCoeff
  have hr := p.hr
  have hκ := p.kappa_pos
  have hden : 0 < p.r + p.kappa * μ.real D := by positivity
  rw [div_lt_one hden]
  linarith [p.hr]

theorem bellmanContractionCoeff_mono {p : SearchParams} {μ₁ μ₂ : Measure ℝ} {D : Set ℝ}
    (hμ : μ₁.real D ≤ μ₂.real D) :
    bellmanContractionCoeff p μ₁ D ≤ bellmanContractionCoeff p μ₂ D := by
  unfold bellmanContractionCoeff
  have hr := p.hr
  have hκ := p.kappa_pos
  have hd1 : 0 < p.r + p.kappa * μ₁.real D := by positivity
  have hd2 : 0 < p.r + p.kappa * μ₂.real D := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hkr : 0 ≤ p.kappa * p.r * (μ₂.real D - μ₁.real D) :=
    mul_nonneg (mul_pos hκ hr).le (sub_nonneg.mpr hμ)
  linarith

/-- **Resolvent Comparison Lemma**: If `bellmanGap h₁ z₁ = 0`, `bellmanGap h₂ z₂ = 0`, and
`h₂ - h₁ ≤ C` (`0 ≤ C`) a.e. on `D`, then `z₂ - z₁ ≤ K * C` where
`K = κ * μ(D) / (r + κ * μ(D))`. -/
theorem bellmanGap_sub_le (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IntegrableOn h₁ D μ) (hh₂ : IntegrableOn h₂ D μ)
    {z₁ z₂ C : ℝ} (hC : 0 ≤ C)
    (hz₁ : bellmanGap p μ D h₁ z₁ = 0) (hz₂ : bellmanGap p μ D h₂ z₂ = 0)
    (hle : ∀ᵐ y ∂(μ.restrict D), h₂ y - h₁ y ≤ C) :
    z₂ - z₁ ≤ bellmanContractionCoeff p μ D * C := by
  have h_le_C : z₂ - z₁ ≤ C := by
    by_contra hgt
    push Not at hgt
    have hmax_le : ∀ᵐ y ∂(μ.restrict D), max (h₂ y - z₂) 0 ≤ max (h₁ y - z₁) 0 := by
      filter_upwards [hle] with y hy
      exact max_le_max (by linarith) le_rfl
    have hint_le : ∫ y in D, max (h₂ y - z₂) 0 ∂μ ≤ ∫ y in D, max (h₁ y - z₁) 0 ∂μ :=
      integral_mono_ae (integrableOn_max_sub hh₂ z₂) (integrableOn_max_sub hh₁ z₁) hmax_le
    have hr1 : p.r * z₁ = p.kappa * ∫ y in D, max (h₁ y - z₁) 0 ∂μ := by
      unfold bellmanGap at hz₁; linarith
    have hr2 : p.r * z₂ = p.kappa * ∫ y in D, max (h₂ y - z₂) 0 ∂μ := by
      unfold bellmanGap at hz₂; linarith
    have hz_le : z₂ ≤ z₁ := by nlinarith [p.hr, p.kappa_pos]
    linarith
  have hmax_sub : ∀ᵐ y ∂(μ.restrict D),
      max (h₂ y - z₂) 0 - max (h₁ y - z₁) 0 ≤ C - (z₂ - z₁) := by
    filter_upwards [hle] with y hy
    calc
      max (h₂ y - z₂) 0 - max (h₁ y - z₁) 0
          ≤ max ((h₂ y - z₂) - (h₁ y - z₁)) 0 := max_sub_max_le_max_sub _ _
      _ = max ((h₂ y - h₁ y) - (z₂ - z₁)) 0 := by ring_nf
      _ ≤ max (C - (z₂ - z₁)) 0 := max_le_max (by linarith) le_rfl
      _ = C - (z₂ - z₁) := max_eq_left (sub_nonneg.mpr h_le_C)
  have hint1 := integrableOn_max_sub hh₁ z₁
  have hint2 := integrableOn_max_sub hh₂ z₂
  have hint_sub :
      ∫ y in D, (max (h₂ y - z₂) 0 - max (h₁ y - z₁) 0) ∂μ ≤
        μ.real D * (C - (z₂ - z₁)) := by
    calc
      ∫ y in D, (max (h₂ y - z₂) 0 - max (h₁ y - z₁) 0) ∂μ
          ≤ ∫ _ in D, (C - (z₂ - z₁)) ∂μ :=
            integral_mono_ae (hint2.sub hint1)
              (integrableOn_const (C := C - (z₂ - z₁)) (hs := measure_ne_top_of_finite_restrict))
              hmax_sub
      _ = μ.real D * (C - (z₂ - z₁)) := by rw [setIntegral_const, smul_eq_mul]
  have hr_sub :
      p.r * (z₂ - z₁) =
        p.kappa * ∫ y in D, (max (h₂ y - z₂) 0 - max (h₁ y - z₁) 0) ∂μ := by
    unfold bellmanGap at hz₁ hz₂
    rw [integral_sub hint2 hint1]
    linarith
  have hmul :
      (p.r + p.kappa * μ.real D) * (z₂ - z₁) ≤ (p.kappa * μ.real D) * C := by
    nlinarith [p.kappa_pos]
  have hr := p.hr
  have hκ := p.kappa_pos
  have hden : 0 < p.r + p.kappa * μ.real D := by positivity
  unfold bellmanContractionCoeff
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

theorem bellmanGap_abs_sub_le (p : SearchParams) (μ : Measure ℝ) (D : Set ℝ)
    [IsFiniteMeasure (μ.restrict D)] {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IntegrableOn h₁ D μ) (hh₂ : IntegrableOn h₂ D μ)
    {z₁ z₂ C : ℝ} (hC : 0 ≤ C)
    (hz₁ : bellmanGap p μ D h₁ z₁ = 0) (hz₂ : bellmanGap p μ D h₂ z₂ = 0)
    (habs : ∀ᵐ y ∂(μ.restrict D), |h₁ y - h₂ y| ≤ C) :
    |z₁ - z₂| ≤ bellmanContractionCoeff p μ D * C := by
  rw [abs_le]
  constructor
  · have h21 : ∀ᵐ y ∂(μ.restrict D), h₂ y - h₁ y ≤ C := by
      filter_upwards [habs] with y hy
      rw [abs_sub_comm] at hy
      exact (abs_le.mp hy).2
    linarith [bellmanGap_sub_le p μ D hh₁ hh₂ hC hz₁ hz₂ h21]
  · have h12 : ∀ᵐ y ∂(μ.restrict D), h₁ y - h₂ y ≤ C := by
      filter_upwards [habs] with y hy
      exact (abs_le.mp hy).2
    exact bellmanGap_sub_le p μ D hh₂ hh₁ hC hz₂ hz₁ h12

/-- Integrability of `y ↦ f x y - extendIcc hlo W y` on `Set.Icc lo hi`. -/
theorem integrableOn_bellman_rhs {lo hi : ℝ} (hlo : lo ≤ hi) {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))] {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (W : ↥(Set.Icc lo hi) →ᵇ ℝ) {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    IntegrableOn (fun y => f x y - extendIcc hlo W y) (Set.Icc lo hi) μ := by
  have hfx : ContinuousOn (fun y => f x y) (Set.Icc lo hi) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
  have hW : Continuous (extendIcc hlo W) := continuous_extendIcc hlo W.continuous
  exact continuousOn_Icc_integrableOn (hfx.sub hW.continuousOn)

/-- Pointwise evaluation of the Bellman resolvent operator `Φ(W)` on `↥(Set.Icc lo hi)`. -/
noncomputable def bellmanResolventFun (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (W : ↥(Set.Icc lo hi) →ᵇ ℝ) (x : ↥(Set.Icc lo hi)) : ℝ :=
  bellmanResolventScalar p μ (Set.Icc lo hi)
    (fun y => f x.1 y - extendIcc hlo W y)
    (integrableOn_bellman_rhs hlo hf_cont W x.2)

theorem bellmanResolventFun_continuous (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (W : ↥(Set.Icc lo hi) →ᵇ ℝ) :
    Continuous (bellmanResolventFun p μ hlo hf_cont W) := by
  have huc : UniformContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf_cont
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ_pos, fun x' hx' => ?_⟩
  have hdist_f : ∀ y ∈ Set.Icc lo hi, |f x' y - f x y| < ε := by
    intro y hy
    have hprod : dist (x'.1, y) (x.1, y) < δ := by
      simpa [Prod.dist_eq, Subtype.dist_eq, max_eq_left dist_nonneg] using hx'
    exact hδ (x'.1, y) ⟨x'.2, hy⟩ (x.1, y) ⟨x.2, hy⟩ hprod
  have hC : 0 ≤ ε := hε.le
  have habs : ∀ᵐ y ∂(μ.restrict (Set.Icc lo hi)),
      |(f x' y - extendIcc hlo W y) - (f x y - extendIcc hlo W y)| ≤ ε := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_
    ring_nf
    exact (hdist_f y hy).le
  have h1 := integrableOn_bellman_rhs (μ := μ) hlo hf_cont W x'.2
  have h2 := integrableOn_bellman_rhs (μ := μ) hlo hf_cont W x.2
  have hs1 := bellmanResolventScalar_spec p μ (Set.Icc lo hi) h1
  have hs2 := bellmanResolventScalar_spec p μ (Set.Icc lo hi) h2
  have hbound := bellmanGap_abs_sub_le p μ (Set.Icc lo hi) h1 h2 hC hs1.2 hs2.2 habs
  have hK : bellmanContractionCoeff p μ (Set.Icc lo hi) < 1 :=
    bellmanContractionCoeff_lt_one p μ (Set.Icc lo hi)
  calc
    dist (bellmanResolventFun p μ hlo hf_cont W x') (bellmanResolventFun p μ hlo hf_cont W x)
        = |bellmanResolventScalar p μ (Set.Icc lo hi) _ h1 -
            bellmanResolventScalar p μ (Set.Icc lo hi) _ h2| := Real.dist_eq _ _
    _ ≤ bellmanContractionCoeff p μ (Set.Icc lo hi) * ε := hbound
    _ < 1 * ε := mul_lt_mul_of_pos_right hK hε
    _ = ε := one_mul ε

/-- The Bellman resolvent operator `Φ : (Icc lo hi →ᵇ ℝ) → (Icc lo hi →ᵇ ℝ)`. -/
noncomputable def bellmanResolventOp (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (W : ↥(Set.Icc lo hi) →ᵇ ℝ) : ↥(Set.Icc lo hi) →ᵇ ℝ :=
  letI : CompactSpace ↥(Set.Icc lo hi) := isCompact_iff_compactSpace.mp isCompact_Icc
  BoundedContinuousFunction.mkOfCompact
    ⟨bellmanResolventFun p μ hlo hf_cont W, bellmanResolventFun_continuous p μ hlo hf_cont W⟩

theorem bellmanResolventOp_contractingWith (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi)) :
    ContractingWith
      ⟨bellmanContractionCoeff p μ (Set.Icc lo hi),
        bellmanContractionCoeff_nonneg p μ (Set.Icc lo hi)⟩
      (bellmanResolventOp p μ hlo hf_cont) := by
  refine ⟨bellmanContractionCoeff_lt_one p μ (Set.Icc lo hi), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ => ?_
  change dist (bellmanResolventOp p μ hlo hf_cont W₁) (bellmanResolventOp p μ hlo hf_cont W₂) ≤
    bellmanContractionCoeff p μ (Set.Icc lo hi) * dist W₁ W₂
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (bellmanContractionCoeff_nonneg p μ _) dist_nonneg)]
  intro x
  have h1 := integrableOn_bellman_rhs (μ := μ) hlo hf_cont W₁ x.2
  have h2 := integrableOn_bellman_rhs (μ := μ) hlo hf_cont W₂ x.2
  have hs1 := bellmanResolventScalar_spec p μ (Set.Icc lo hi) h1
  have hs2 := bellmanResolventScalar_spec p μ (Set.Icc lo hi) h2
  have habs : ∀ᵐ y ∂(μ.restrict (Set.Icc lo hi)),
      |(f x.1 y - extendIcc hlo W₁ y) - (f x.1 y - extendIcc hlo W₂ y)| ≤ dist W₁ W₂ := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_
    have heq : |(f x.1 y - extendIcc hlo W₁ y) - (f x.1 y - extendIcc hlo W₂ y)| =
        dist (W₁ ⟨y, hy⟩) (W₂ ⟨y, hy⟩) := by
      rw [extendIcc_eq hlo W₁ hy, extendIcc_eq hlo W₂ hy, Real.dist_eq, abs_sub_comm]
      congr 1; ring
    rw [heq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  exact bellmanGap_abs_sub_le p μ (Set.Icc lo hi) h1 h2 dist_nonneg hs1.2 hs2.2 habs

/-- Canonical continuous Bellman value function on `ℝ` (clamped outside `[lo, hi]`). -/
noncomputable def bellmanValue (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi)) : ℝ → ℝ :=
  letI : Nonempty ↥(Set.Icc lo hi) := ⟨⟨lo, ⟨le_rfl, hlo⟩⟩⟩
  let hcontract := bellmanResolventOp_contractingWith p μ hlo hf_cont
  let Wbc : ↥(Set.Icc lo hi) →ᵇ ℝ := hcontract.fixedPoint (bellmanResolventOp p μ hlo hf_cont)
  extendIcc hlo Wbc

theorem bellmanValue_continuous (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi)) :
    Continuous (bellmanValue p μ hlo hf_cont) :=
  continuous_extendIcc hlo (BoundedContinuousFunction.continuous _)

theorem bellmanValue_bellmanGap_zero (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    bellmanGap p μ (Set.Icc lo hi) (fun y => f x y - bellmanValue p μ hlo hf_cont y)
      (bellmanValue p μ hlo hf_cont x) = 0 := by
  let : Nonempty ↥(Set.Icc lo hi) := ⟨⟨lo, ⟨le_rfl, hlo⟩⟩⟩
  let hcontract := bellmanResolventOp_contractingWith p μ hlo hf_cont
  set Wbc : ↥(Set.Icc lo hi) →ᵇ ℝ := hcontract.fixedPoint (bellmanResolventOp p μ hlo hf_cont)
  have hfix : bellmanResolventOp p μ hlo hf_cont Wbc = Wbc := hcontract.fixedPoint_isFixedPt
  have hpt : bellmanValue p μ hlo hf_cont x = bellmanResolventFun p μ hlo hf_cont Wbc ⟨x, hx⟩ := by
    simp only [bellmanValue]
    rw [extendIcc_eq hlo Wbc hx]
    exact congr_arg (fun g : ↥(Set.Icc lo hi) →ᵇ ℝ => g ⟨x, hx⟩) hfix.symm
  have hW_eq : bellmanValue p μ hlo hf_cont = extendIcc hlo Wbc := rfl
  rw [hpt, hW_eq]
  exact (bellmanResolventScalar_spec p μ (Set.Icc lo hi)
    (integrableOn_bellman_rhs (μ := μ) hlo hf_cont Wbc hx)).2

/-- **Lemma 1 (Shimer & Smith 2000 — Existence, Uniqueness, and Properties of `W_μ`)**:
For any finite measure `μ` on `[lo, hi]` and continuous production `f`:
1. `W = bellmanValue ...` is continuous and nonnegative on `[lo, hi]`.
2. `W` satisfies the Bellman optimality equation `BellmanEqOn p f μ (Set.Icc lo hi) W`.
3. Any measurable bounded solution `W'` on `[lo, hi]` agrees with `W` everywhere on `[lo, hi]`. -/
theorem bellman_value_exists_unique (p : SearchParams) (μ : Measure ℝ) {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi)) :
    let W := bellmanValue p μ hlo hf_cont
    ContinuousOn W (Set.Icc lo hi) ∧
      (∀ x ∈ Set.Icc lo hi, 0 ≤ W x) ∧
      BellmanEqOn p f μ (Set.Icc lo hi) W ∧
      (∀ W' : ℝ → ℝ, Measurable W' → BddAbove ((fun x => |W' x|) '' Set.Icc lo hi) →
        BellmanEqOn p f μ (Set.Icc lo hi) W' →
        ∀ x ∈ Set.Icc lo hi, W' x = W x) := by
  let : Nonempty ↥(Set.Icc lo hi) := ⟨⟨lo, ⟨le_rfl, hlo⟩⟩⟩
  let hcontract := bellmanResolventOp_contractingWith p μ hlo hf_cont
  set Wbc : ↥(Set.Icc lo hi) →ᵇ ℝ := hcontract.fixedPoint (bellmanResolventOp p μ hlo hf_cont)
  set W := bellmanValue p μ hlo hf_cont
  have hfix : bellmanResolventOp p μ hlo hf_cont Wbc = Wbc := hcontract.fixedPoint_isFixedPt
  have hW_cont : Continuous W := bellmanValue_continuous p μ hlo hf_cont
  have hW_nonneg : ∀ x ∈ Set.Icc lo hi, 0 ≤ W x := by
    intro x hx
    have hpt : W x = bellmanResolventFun p μ hlo hf_cont Wbc ⟨x, hx⟩ := by
      simp only [W, bellmanValue]
      rw [extendIcc_eq hlo Wbc hx]
      exact congr_arg (fun g : ↥(Set.Icc lo hi) →ᵇ ℝ => g ⟨x, hx⟩) hfix.symm
    rw [hpt]
    exact (bellmanResolventScalar_spec p μ (Set.Icc lo hi)
      (integrableOn_bellman_rhs (μ := μ) hlo hf_cont Wbc hx)).1
  have hW_bell : BellmanEqOn p f μ (Set.Icc lo hi) W := by
    intro x hx
    have hgap := bellmanValue_bellmanGap_zero p μ hlo hf_cont hx
    have hmeas_sec := measurableSet_matchingSection_inter_Icc hlo hf_cont hW_cont.measurable hx
    rw [setIntegral_matchingSection_surplus_eq_max measurableSet_Icc hmeas_sec]
    unfold bellmanGap at hgap
    linarith
  refine ⟨hW_cont.continuousOn, hW_nonneg, hW_bell, ?_⟩
  intro W' hW'_meas hW'_bdd hW'_bell x hx
  have hW'_int : IntegrableOn W' (Set.Icc lo hi) μ := by
    obtain ⟨C, hC⟩ := hW'_bdd
    have hbound : ∀ y ∈ Set.Icc lo hi, ‖W' y‖ ≤ C := fun y hy => hC ⟨y, hy, rfl⟩
    exact (integrable_const C).mono' hW'_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy =>
        by simpa [Real.norm_eq_abs] using hbound y hy)
  have hW_int : IntegrableOn W (Set.Icc lo hi) μ :=
    continuousOn_Icc_integrableOn (μ := μ) hW_cont.continuousOn
  have hdiff_bdd : BddAbove ((fun y => |W' y - W y|) '' Set.Icc lo hi) := by
    obtain ⟨C', hC'⟩ := hW'_bdd
    obtain ⟨mW, hmW⟩ := (isCompact_Icc.image_of_continuousOn hW_cont.abs.continuousOn).bddAbove
    refine ⟨C' + mW, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    calc
      |W' y - W y| ≤ |W' y| + |W y| := abs_sub _ _
      _ ≤ C' + mW := add_le_add (hC' ⟨y, hy, rfl⟩) (hmW ⟨y, hy, rfl⟩)
  set M : ℝ := sSup ((fun y => |W' y - W y|) '' Set.Icc lo hi)
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (le_csSup hdiff_bdd ⟨x, hx, rfl⟩)
  have hM_le : ∀ y ∈ Set.Icc lo hi, |W' y - W y| ≤ M := fun y hy => le_csSup hdiff_bdd ⟨y, hy, rfl⟩
  have hpt_bound : ∀ y ∈ Set.Icc lo hi,
      |W' y - W y| ≤ bellmanContractionCoeff p μ (Set.Icc lo hi) * M := by
    intro y hy
    have hfy_cont : ContinuousOn (fun z => f y z) (Set.Icc lo hi) :=
      hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hy, hz⟩)
    have hfy_int : IntegrableOn (fun z => f y z) (Set.Icc lo hi) μ :=
      continuousOn_Icc_integrableOn (μ := μ) hfy_cont
    have hh1 : IntegrableOn (fun z => f y z - W' z) (Set.Icc lo hi) μ := hfy_int.sub hW'_int
    have hh2 : IntegrableOn (fun z => f y z - W z) (Set.Icc lo hi) μ := hfy_int.sub hW_int
    have hmeas1 := measurableSet_matchingSection_inter_Icc hlo hf_cont hW'_meas hy
    have hgap1 : bellmanGap p μ (Set.Icc lo hi) (fun z => f y z - W' z) (W' y) = 0 := by
      have hb := hW'_bell y hy
      rw [setIntegral_matchingSection_surplus_eq_max measurableSet_Icc hmeas1] at hb
      unfold bellmanGap; linarith
    have hgap2 := bellmanValue_bellmanGap_zero p μ hlo hf_cont hy
    have habs : ∀ᵐ z ∂(μ.restrict (Set.Icc lo hi)),
        |(f y z - W' z) - (f y z - W z)| ≤ M := by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun z hz => ?_
      have heq : |(f y z - W' z) - (f y z - W z)| = |W' z - W z| := by
        rw [abs_sub_comm]; congr 1; ring
      rw [heq]
      exact hM_le z hz
    exact bellmanGap_abs_sub_le p μ (Set.Icc lo hi) hh1 hh2 hM_nonneg hgap1 hgap2 habs
  have hM_le_KM : M ≤ bellmanContractionCoeff p μ (Set.Icc lo hi) * M := by
    refine csSup_le ⟨|W' x - W x|, ⟨x, hx, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hpt_bound y hy
  have hM0 : M = 0 := by
    have hK_lt := bellmanContractionCoeff_lt_one p μ (Set.Icc lo hi)
    nlinarith
  have hzero : |W' x - W x| ≤ 0 := by rw [← hM0]; exact hM_le x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Explicit upper bound `W x ≤ K * M_f` for `bellmanValue` when `f ≤ M_f` (`0 ≤ M_f`). -/
theorem bellmanValue_le_bound {p : SearchParams} {μ : Measure ℝ} {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    {M_f : ℝ} (hM_nonneg : 0 ≤ M_f) (hf_le : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y ≤ M_f)
    {x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    bellmanValue p μ hlo hf_cont x ≤ bellmanContractionCoeff p μ (Set.Icc lo hi) * M_f := by
  set W := bellmanValue p μ hlo hf_cont
  have hprops := bellman_value_exists_unique p μ hlo hf_cont
  have hW_nonneg := hprops.2.1
  have hgap := bellmanValue_bellmanGap_zero p μ hlo hf_cont hx
  have hfx_cont : ContinuousOn (fun y => f x y) (Set.Icc lo hi) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx, hy⟩)
  have hint_lhs := integrableOn_max_sub
    ((continuousOn_Icc_integrableOn (μ := μ) hfx_cont).sub
      (continuousOn_Icc_integrableOn (μ := μ) hprops.1)) (W x)
  have hmono_int :
      ∫ y in Set.Icc lo hi, max (f x y - W y - W x) 0 ∂μ ≤
        ∫ _ in Set.Icc lo hi, max (M_f - W x) 0 ∂μ := by
    refine integral_mono_ae hint_lhs
      (integrableOn_const (C := max (M_f - W x) 0) (hs := measure_ne_top_of_finite_restrict)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_
    exact max_le_max (by linarith [hf_le x hx y hy, hW_nonneg y hy]) le_rfl
  rw [setIntegral_const, smul_eq_mul] at hmono_int
  have hrW : p.r * W x ≤ p.kappa * (μ.real (Set.Icc lo hi) * max (M_f - W x) 0) := by
    unfold bellmanGap at hgap
    nlinarith [p.kappa_pos]
  by_cases hle : W x ≤ M_f
  · rw [max_eq_left (sub_nonneg.mpr hle)] at hrW
    have hr := p.hr
    have hκ := p.kappa_pos
    have hden : 0 < p.r + p.kappa * μ.real (Set.Icc lo hi) := by positivity
    unfold bellmanContractionCoeff
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith
  · have hlt : M_f < W x := not_le.mp hle
    rw [max_eq_right (by linarith : M_f - W x ≤ 0), mul_zero, mul_zero] at hrW
    have hW0 : W x ≤ 0 := by nlinarith [p.hr]
    have hKM : 0 ≤ bellmanContractionCoeff p μ (Set.Icc lo hi) * M_f :=
      mul_nonneg (bellmanContractionCoeff_nonneg _ _ _) hM_nonneg
    linarith

/-- Monotonicity of `bellmanValue` when `f(·, y)` is nondecreasing. -/
theorem bellmanValue_monotoneOn {p : SearchParams} {μ : Measure ℝ} {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_mono : ∀ y ∈ Set.Icc lo hi, MonotoneOn (fun x => f x y) (Set.Icc lo hi)) :
    MonotoneOn (bellmanValue p μ hlo hf_cont) (Set.Icc lo hi) := by
  set W := bellmanValue p μ hlo hf_cont
  have hW_cont := bellmanValue_continuous p μ hlo hf_cont
  intro x₁ hx₁ x₂ hx₂ hx
  have hC : (0 : ℝ) ≤ 0 := le_rfl
  have hfx₁ : ContinuousOn (fun y => f x₁ y) (Set.Icc lo hi) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx₁, hy⟩)
  have hfx₂ : ContinuousOn (fun y => f x₂ y) (Set.Icc lo hi) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx₂, hy⟩)
  have hh1 : IntegrableOn (fun y => f x₁ y - W y) (Set.Icc lo hi) μ :=
    (continuousOn_Icc_integrableOn (μ := μ) hfx₁).sub
      (continuousOn_Icc_integrableOn (μ := μ) hW_cont.continuousOn)
  have hh2 : IntegrableOn (fun y => f x₂ y - W y) (Set.Icc lo hi) μ :=
    (continuousOn_Icc_integrableOn (μ := μ) hfx₂).sub
      (continuousOn_Icc_integrableOn (μ := μ) hW_cont.continuousOn)
  have hle : ∀ᵐ y ∂(μ.restrict (Set.Icc lo hi)),
      (f x₁ y - W y) - (f x₂ y - W y) ≤ 0 := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_
    linarith [hf_mono y hy hx₁ hx₂ hx]
  have hsub := bellmanGap_sub_le p μ (Set.Icc lo hi) hh2 hh1 hC
    (bellmanValue_bellmanGap_zero p μ hlo hf_cont hx₂)
    (bellmanValue_bellmanGap_zero p μ hlo hf_cont hx₁) hle
  linarith

/-- Explicit Lipschitz continuity of `bellmanValue` on `[lo, hi]` with constant
`(κ * μ([lo, hi]) / (r + κ * μ([lo, hi]))) * L_f`. -/
theorem bellmanValue_lipschitzOn {p : SearchParams} {μ : Measure ℝ} {lo hi : ℝ}
    (hlo : lo ≤ hi) [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    {L_f : ℝ} (hL_nonneg : 0 ≤ L_f)
    (hf_lip : ∀ x₁ ∈ Set.Icc lo hi, ∀ x₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi,
      |f x₁ y - f x₂ y| ≤ L_f * |x₁ - x₂|)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc lo hi) (hx₂ : x₂ ∈ Set.Icc lo hi) :
    |bellmanValue p μ hlo hf_cont x₁ - bellmanValue p μ hlo hf_cont x₂| ≤
      bellmanContractionCoeff p μ (Set.Icc lo hi) * (L_f * |x₁ - x₂|) := by
  set W := bellmanValue p μ hlo hf_cont
  have hW_cont := bellmanValue_continuous p μ hlo hf_cont
  have hfx₁ : ContinuousOn (fun y => f x₁ y) (Set.Icc lo hi) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx₁, hy⟩)
  have hfx₂ : ContinuousOn (fun y => f x₂ y) (Set.Icc lo hi) :=
    hf_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨hx₂, hy⟩)
  have hh1 := (continuousOn_Icc_integrableOn (μ := μ) hfx₁).sub
    (continuousOn_Icc_integrableOn (μ := μ) hW_cont.continuousOn)
  have hh2 := (continuousOn_Icc_integrableOn (μ := μ) hfx₂).sub
    (continuousOn_Icc_integrableOn (μ := μ) hW_cont.continuousOn)
  have habs : ∀ᵐ y ∂(μ.restrict (Set.Icc lo hi)),
      |(f x₁ y - W y) - (f x₂ y - W y)| ≤ L_f * |x₁ - x₂| := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_
    ring_nf
    exact hf_lip x₁ hx₁ x₂ hx₂ y hy
  exact bellmanGap_abs_sub_le p μ (Set.Icc lo hi) hh1 hh2 (mul_nonneg hL_nonneg (abs_nonneg _))
    (bellmanValue_bellmanGap_zero p μ hlo hf_cont hx₁)
    (bellmanValue_bellmanGap_zero p μ hlo hf_cont hx₂) habs

/-- Helper: `withDensity (ENNReal.ofReal ∘ u)` has finite measure when `u ≤ ℓ` and `IntegrableOn ℓ`. -/
theorem isFiniteMeasure_restrict_withDensity_ofReal {ν : Measure ℝ} {D : Set ℝ}
    {u ℓ : ℝ → ℝ} (hD : MeasurableSet D) (hu_le : ∀ x ∈ D, 0 ≤ u x ∧ u x ≤ ℓ x)
    (hℓ_int : IntegrableOn ℓ D ν) :
    IsFiniteMeasure ((ν.restrict D).withDensity (fun y => ENNReal.ofReal (u y))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ y, ENNReal.ofReal (u y) ∂(ν.restrict D) ≤
      ∫⁻ y, ‖ℓ y‖ₑ ∂(ν.restrict D) := by
    refine lintegral_mono_ae ?_
    refine (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have h := hu_le y hy
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h.2.trans (le_trans (le_abs_self _) (by simp)))
  exact lt_of_le_of_lt hle hℓ_int.2

end BellmanExistence

end ShimerSmithAssortativeSearch
