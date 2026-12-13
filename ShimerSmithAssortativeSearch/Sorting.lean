/-
Copyright (c) 2026 Formalization of Shimer & Smith (2000). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ShimerSmithAssortativeSearch.Basic
import ShimerSmithAssortativeSearch.BeckerCounterexample
import ShimerSmithAssortativeSearch.LogSupermodularity
import ShimerSmithAssortativeSearch.Existence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sorting: Envelope Theorem, Theorem 1 (Quasiconcavity), Theorem 2 (PAM / NAM), and Witnesses

Formalizes the sorting core of Shimer & Smith (2000), *"Assortative Matching and Search"*
(*Econometrica* 68(2): 343–370):

* **Characterization bridges** (`equilibrium_pam_iff_convex_sections`,
  `supermodular_not_sufficient_for_sorting`).
* **Bellman value derivative / envelope identity** (`bellman_hasDerivAt`, `bellman_hasDerivAt_rho`,
  `bellmanDerivExpr_continuousOn`): at any interior type `x ∈ (lo, hi)` whose zero-surplus
  boundary `{y ∈ [lo, hi] | surplus f W x y = 0}` has `μ`-measure zero,
  `W'(x) = (ρ * ∫ y in M(x) ∩ [lo, hi], f_1 x y ∂μ) / (2 * r + ρ * (μ (M(x) ∩ [lo, hi])).toReal)`,
  where `ρ = α / (r + δ) = 2 * κ`.
* **Theorem 1 (Quasiconcavity & Convex Matching Sections)**: under log-supermodularity of
  `(f, f_1, f_{12})`, net surplus is quasiconcave on `[lo, hi]` and matching sets have convex
  sections (both general weak LSPM and strict single-crossing versions, plus the NAM dual).
* **Theorem 2 (PAM & NAM Sufficiency)**: log-supermodularity of `(f, f_1, f_{12})` implies
  `IsLatticePAMOn` and monotone matching bounds; submodularity together with log-submodularity of
  `(f, f_1, -f_{12})` implies `IsAntiLatticeNAMOn` and antitone matching bounds.
* **Concrete smooth witnesses** connecting `Existence.lean` (`bellmanValue`) with Theorems 1–2
  and explicit steady-state equilibrium densities.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace ShimerSmithAssortativeSearch

/-! ## Geometric Characterization Bridges -/

/-- In a symmetric Bellman equilibrium with `f x x ≥ 0`, PAM is equivalent to convex
sections (the diagonal is automatic under PAM, and assumed for the converse). -/
theorem equilibrium_pam_iff_convex_sections {X : Type*} [LinearOrder X] [MeasurableSpace X]
    {p : SearchParams} {f : X → X → ℝ} {μ : Measure X} {W : X → ℝ}
    (hBell : BellmanEq p f μ W) (hsym : IsSymmetricSet (matchingSet f W))
    (hf_nonneg : ∀ x, 0 ≤ f x x) (hdiag : HasDiagonal (matchingSet f W)) :
    IsLatticePAM (matchingSet f W) ↔ HasConvexSections (matchingSet f W) :=
  ⟨fun hpam => equilibrium_lattice_implies_convex_sections hBell hsym hpam hf_nonneg,
    fun hconv => symmetric_convex_diagonal_implies_pam hsym hconv hdiag⟩

/-- Strict supermodularity (Becker's condition) does not imply sorting under frictions. -/
theorem supermodular_not_sufficient_for_sorting :
    ∃ (p : SearchParams) (f : Fin 4 → Fin 4 → ℝ) (ℓ W u : Fin 4 → ℝ),
      StrictSupermodular f ∧ SteadyStateEquilibrium p f Measure.count ℓ W u ∧
      ¬ IsLatticePAM (matchingSet f W) := by
  obtain ⟨p, f, ℓ, W, u, -, -, -, hs, -, -, -, he, -, hn, -⟩ :=
    becker_supermodular_not_sufficient_for_pam
  exact ⟨p, f, ℓ, W, u, hs, he, hn⟩

/-! ## Bellman Value Derivative (Envelope Identity) -/

/-- Effective meeting-discount parameter `ρ = α / (r + δ) = 2 * κ`. -/
noncomputable def rho (p : SearchParams) : ℝ := p.α / (p.r + p.δ)

lemma rho_pos (p : SearchParams) : 0 < rho p :=
  div_pos p.hα (add_pos p.hr p.hδ)

lemma rho_eq_two_mul_kappa (p : SearchParams) : rho p = 2 * p.kappa := by
  unfold rho SearchParams.kappa
  have hrδ : p.r + p.δ ≠ 0 := (add_pos p.hr p.hδ).ne'
  field_simp

/-- Closed-form envelope expression for `W'(x)` on `[lo, hi]`. -/
noncomputable def bellmanDerivExpr (p : SearchParams) (f f_1 : ℝ → ℝ → ℝ)
    (μ : Measure ℝ) (W : ℝ → ℝ) (lo hi x : ℝ) : ℝ :=
  (p.kappa * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ) /
    (p.r + p.kappa * μ.real (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi))

lemma bellmanDerivExpr_denom_pos (p : SearchParams) (μ : Measure ℝ) (s : Set ℝ) :
    0 < p.r + p.kappa * μ.real s :=
  add_pos_of_pos_of_nonneg p.hr (mul_nonneg p.kappa_pos.le ENNReal.toReal_nonneg)

lemma bellmanDerivExpr_eq_rho (p : SearchParams) (f f_1 : ℝ → ℝ → ℝ)
    (μ : Measure ℝ) (W : ℝ → ℝ) (lo hi x : ℝ) :
    bellmanDerivExpr p f f_1 μ W lo hi x =
      (rho p * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ) /
        (2 * p.r + rho p * (μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)).toReal) := by
  unfold bellmanDerivExpr
  rw [rho_eq_two_mul_kappa]
  change (p.kappa * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ) /
      (p.r + p.kappa * (μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)).toReal) = _
  have hden : p.r + p.kappa * (μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)).toReal ≠ 0 := by
    change p.r + p.kappa * μ.real (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) ≠ 0
    exact (bellmanDerivExpr_denom_pos p μ _).ne'
  calc
    (p.kappa * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ) /
        (p.r + p.kappa * (μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)).toReal)
        = (2 * (p.kappa * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ)) /
            (2 * (p.r + p.kappa * (μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)).toReal)) := by
          rw [mul_div_mul_left _ _ (by norm_num)]
    _ = ((2 * p.kappa) * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ) /
          (2 * p.r + (2 * p.kappa) * (μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)).toReal) := by
          ring

lemma bellmanDerivExpr_eq_rho_of_restrict (p : SearchParams) (f f_1 : ℝ → ℝ → ℝ)
    (μ : Measure ℝ) (W : ℝ → ℝ) (lo hi x : ℝ)
    (hsupp : μ (Set.Icc lo hi)ᶜ = 0) :
    bellmanDerivExpr p f f_1 μ W lo hi x =
      (rho p * ∫ y in matchingSection (matchingSet f W) x, f_1 x y ∂μ) /
        (2 * p.r + rho p * (μ (matchingSection (matchingSet f W) x)).toReal) := by
  rw [bellmanDerivExpr_eq_rho]
  have hs_ae : matchingSection (matchingSet f W) x ∩ Set.Icc lo hi =ᵐ[μ]
      matchingSection (matchingSet f W) x := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.2 Set.inter_subset_left, measure_empty], ?_⟩
    refine measure_mono_null (fun y hy => ?_) hsupp
    intro hyD
    exact hy.2 ⟨hy.1, hyD⟩
  have h_ae : μ.restrict (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) =
      μ.restrict (matchingSection (matchingSet f W) x) :=
    Measure.restrict_congr_set hs_ae
  have hmeas : μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) =
      μ (matchingSection (matchingSet f W) x) :=
    measure_congr hs_ae
  rw [h_ae, hmeas]

private lemma measure_Icc_lt_top {μ : Measure ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))] : μ (Set.Icc lo hi) < ⊤ := by
  simpa [Measure.restrict_apply_univ] using measure_lt_top (μ.restrict (Set.Icc lo hi)) Set.univ

private lemma measurableSet_matchingSection_inter (f : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    {lo hi x : ℝ} (hf_y : ContinuousOn (fun y => f x y) (Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi)) :
    MeasurableSet (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) := by
  have hs_cont : ContinuousOn (fun y => surplus f W x y) (Set.Icc lo hi) :=
    ((hf_y.sub (continuousOn_const (c := W x))).sub hW_cont).congr
      (fun y _ => by simp only [Pi.sub_apply]; unfold surplus; ring)
  have hclosed : IsClosed (Set.Icc lo hi ∩ (fun y => surplus f W x y) ⁻¹' Set.Ici 0) :=
    hs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have heq : matchingSection (matchingSet f W) x ∩ Set.Icc lo hi =
      Set.Icc lo hi ∩ (fun y => surplus f W x y) ⁻¹' Set.Ici 0 := by
    ext y
    simp [matchingSection, matchingSet, Set.mem_preimage, Set.mem_Ici, and_comm]
  rw [heq]
  exact hclosed.measurableSet

private lemma continuousOn_uncurry_fst {f : ℝ → ℝ → ℝ} {D : Set ℝ}
    (hf : ContinuousOn (Function.uncurry f) (D ×ˢ D)) {x : ℝ} (hx : x ∈ D) :
    ContinuousOn (fun y => f x y) D :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hx, hy⟩)

private lemma bellman_sub_lower_bound {p : SearchParams} {f : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    {x x' : ℝ} (hx : x ∈ Set.Icc lo hi) (hx' : x' ∈ Set.Icc lo hi) :
    p.kappa * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, (f x' y - f x y) ∂μ ≤
      (p.r + p.kappa * μ.real (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)) * (W x' - W x) := by
  set D := Set.Icc lo hi
  set Mx := matchingSection (matchingSet f W) x ∩ D
  set Mx' := matchingSection (matchingSet f W) x' ∩ D
  have hMx_meas : MeasurableSet Mx :=
    measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx) hW_cont
  have hMx'_meas : MeasurableSet Mx' :=
    measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx') hW_cont
  have hSx_cont : ContinuousOn (fun y => surplus f W x y) D :=
    ((continuousOn_uncurry_fst hf_cont hx).sub (continuousOn_const (c := W x))).sub hW_cont
  have hSx'_cont : ContinuousOn (fun y => surplus f W x' y) D :=
    ((continuousOn_uncurry_fst hf_cont hx').sub (continuousOn_const (c := W x'))).sub hW_cont
  have hSx_int : IntegrableOn (fun y => surplus f W x y) Mx μ :=
    (continuousOn_Icc_integrableOn hSx_cont).mono_set Set.inter_subset_right
  have hSx'_int : IntegrableOn (fun y => surplus f W x' y) Mx μ :=
    (continuousOn_Icc_integrableOn hSx'_cont).mono_set Set.inter_subset_right
  have hmax_int : IntegrableOn (fun y => max (f x' y - W y - W x') 0) D μ := by
    refine continuousOn_Icc_integrableOn ?_
    exact (ContinuousOn.sup
      (((continuousOn_uncurry_fst hf_cont hx').sub hW_cont).sub (continuousOn_const (c := W x')))
      (continuousOn_const (c := (0 : ℝ)))).congr (fun _ _ => rfl)
  have hWx' : p.r * W x' = p.kappa * ∫ y in D, max (f x' y - W y - W x') 0 ∂μ := by
    rw [hBell x' hx']
    congr 1
    exact setIntegral_matchingSection_surplus_eq_max measurableSet_Icc hMx'_meas
  have hWx : p.r * W x = p.kappa * ∫ y in Mx, surplus f W x y ∂μ := hBell x hx
  have hmono1 : ∫ y in Mx, max (f x' y - W y - W x') 0 ∂μ ≤
      ∫ y in D, max (f x' y - W y - W x') 0 ∂μ :=
    setIntegral_mono_set hmax_int (ae_of_all _ fun y => le_max_right _ _)
      (Eventually.of_forall fun _ h => h.2)
  have hmono2 : ∫ y in Mx, surplus f W x' y ∂μ ≤
      ∫ y in Mx, max (f x' y - W y - W x') 0 ∂μ := by
    refine setIntegral_mono_on hSx'_int (hmax_int.mono_set Set.inter_subset_right) hMx_meas
      fun y _ => ?_
    unfold surplus
    have : f x' y - W x' - W y = f x' y - W y - W x' := by ring
    rw [this]
    exact le_max_left _ _
  have h_diff_int : p.kappa * (∫ y in Mx, (surplus f W x' y - surplus f W x y) ∂μ) ≤
      p.r * (W x' - W x) := by
    have hsub : ∫ y in Mx, (surplus f W x' y - surplus f W x y) ∂μ =
        (∫ y in Mx, surplus f W x' y ∂μ) - ∫ y in Mx, surplus f W x y ∂μ :=
      integral_sub hSx'_int hSx_int
    rw [hsub]
    have hk : 0 ≤ p.kappa := p.kappa_pos.le
    nlinarith [mul_le_mul_of_nonneg_left (hmono2.trans hmono1) hk]
  have h_eq : ∫ y in Mx, (surplus f W x' y - surplus f W x y) ∂μ =
      (∫ y in Mx, (f x' y - f x y) ∂μ) - μ.real Mx * (W x' - W x) := by
    have hf_diff_int : IntegrableOn (fun y => f x' y - f x y) Mx μ :=
      (continuousOn_Icc_integrableOn
        ((continuousOn_uncurry_fst hf_cont hx').sub (continuousOn_uncurry_fst hf_cont hx))).mono_set
        Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ : ℝ => W x' - W x) Mx μ := by
      have hMx_fin : μ Mx < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top
      exact integrableOn_const hMx_fin.ne
    have hfun : (fun y => surplus f W x' y - surplus f W x y) =
        fun y => (f x' y - f x y) - (W x' - W x) := by
      ext y; unfold surplus; ring
    rw [hfun, integral_sub hf_diff_int hc_int, setIntegral_const, smul_eq_mul]
  rw [h_eq] at h_diff_int
  linarith

private lemma bellman_sub_upper_bound {p : SearchParams} {f : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    {x x' : ℝ} (hx : x ∈ Set.Icc lo hi) (hx' : x' ∈ Set.Icc lo hi) :
    (p.r + p.kappa * μ.real (matchingSection (matchingSet f W) x' ∩ Set.Icc lo hi)) * (W x' - W x) ≤
      p.kappa * ∫ y in matchingSection (matchingSet f W) x' ∩ Set.Icc lo hi, (f x' y - f x y) ∂μ := by
  have h := bellman_sub_lower_bound hf_cont hW_cont hBell hx' hx
  have hneg : ∫ y in matchingSection (matchingSet f W) x' ∩ Set.Icc lo hi, (f x y - f x' y) ∂μ =
      - ∫ y in matchingSection (matchingSet f W) x' ∩ Set.Icc lo hi, (f x' y - f x y) ∂μ := by
    rw [← integral_neg]
    congr 1; ext y; ring
  rw [hneg] at h
  linarith

lemma tendsto_measureReal_symmDiff_matchingSection
    {f : ℝ → ℝ → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hx : x ∈ Set.Icc lo hi)
    (hzero : μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0) :
    Tendsto
      (fun x' => μ.real (symmDiff (matchingSection (matchingSet f W) x' ∩ Set.Icc lo hi)
        (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)))
      (𝓝[Set.Icc lo hi] x) (𝓝 0) := by
  set D := Set.Icc lo hi
  set M : ℝ → Set ℝ := fun t => matchingSection (matchingSet f W) t ∩ D
  have hM_meas : ∀ t ∈ D, MeasurableSet (M t) := fun t ht =>
    measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont ht) hW_cont
  have hsd_sub : ∀ x', symmDiff (M x') (M x) ⊆ D := fun x' _ hz => by
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
  have hind_eq : ∀ x' ∈ D,
      μ.real (symmDiff (M x') (M x)) =
        ∫ y in D, |(M x').indicator (fun _ : ℝ => (1 : ℝ)) y -
          (M x).indicator (fun _ : ℝ => (1 : ℝ)) y| ∂μ := by
    intro x' hx'
    have hfun : (fun y => |(M x').indicator (fun _ : ℝ => (1 : ℝ)) y -
          (M x).indicator (fun _ : ℝ => (1 : ℝ)) y|) =
        (symmDiff (M x') (M x)).indicator (fun _ : ℝ => (1 : ℝ)) := by
      ext y
      by_cases h1 : y ∈ M x' <;> by_cases h2 : y ∈ M x <;>
        simp [Set.indicator, Set.mem_symmDiff, h1, h2]
    rw [hfun, setIntegral_indicator ((hM_meas x' hx').symmDiff (hM_meas x hx)),
      Set.inter_eq_self_of_subset_right (hsd_sub x'), setIntegral_const, smul_eq_mul, mul_one]
  have h_int_tendsto :
      Tendsto (fun x' => ∫ y in D, |(M x').indicator (fun _ : ℝ => (1 : ℝ)) y -
          (M x).indicator (fun _ : ℝ => (1 : ℝ)) y| ∂μ)
        (𝓝[D] x) (𝓝 (∫ _ in D, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨1, ?_⟩ ?_
    · filter_upwards [self_mem_nhdsWithin] with x' hx'
      have hf1 : AEStronglyMeasurable ((M x').indicator (fun _ : ℝ => (1 : ℝ))) (μ.restrict D) :=
        aestronglyMeasurable_const.indicator (hM_meas x' hx')
      have hf2 : AEStronglyMeasurable ((M x).indicator (fun _ : ℝ => (1 : ℝ))) (μ.restrict D) :=
        aestronglyMeasurable_const.indicator (hM_meas x hx)
      exact continuous_abs.comp_aestronglyMeasurable (hf1.sub hf2)
    · filter_upwards with x'
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs, abs_abs]
      by_cases h1 : y ∈ M x' <;> by_cases h2 : y ∈ M x <;> simp [Set.indicator, h1, h2]
    · rw [ae_restrict_iff' measurableSet_Icc]
      have h_null : ∀ᵐ y ∂μ, y ∉ {y ∈ D | surplus f W x y = 0} :=
        ae_iff.2 (by simpa using hzero)
      filter_upwards [h_null] with y hy_not hyD
      have hne : surplus f W x y ≠ 0 := fun hz => hy_not ⟨hyD, hz⟩
      have hS_cont : ContinuousWithinAt (fun t => surplus f W t y) D x := by
        have hf_t : ContinuousOn (fun t => f t y) D :=
          hf_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hyD⟩)
        exact (((hf_t.sub hW_cont).sub (continuousOn_const (c := W y))) x hx).congr
          (fun t _ => by simp only [Pi.sub_apply]; unfold surplus; ring)
          (by simp only [Pi.sub_apply]; unfold surplus; ring)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ x' in 𝓝[D] x, surplus f W x' y < 0 := hS_cont.eventually (gt_mem_nhds hlt)
        have hMx_out : y ∉ M x := fun h => hlt.not_ge h.1
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev] with x' hx'
        have hMx'_out : y ∉ M x' := fun h => hx'.not_ge h.1
        simp [Set.indicator, hMx'_out, hMx_out]
      · have hev : ∀ᶠ x' in 𝓝[D] x, 0 < surplus f W x' y := hS_cont.eventually (lt_mem_nhds hgt)
        have hMx_in : y ∈ M x := ⟨hgt.le, hyD⟩
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev] with x' hx'
        have hMx'_in : y ∈ M x' := ⟨hx'.le, hyD⟩
        simp [Set.indicator, hMx'_in, hMx_in]
  rw [integral_zero] at h_int_tendsto
  refine h_int_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x' hx'
  exact (hind_eq x' hx').symm

lemma tendsto_measureReal_matchingSection
    {f : ℝ → ℝ → ℝ} (μ : Measure ℝ) {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hx : x ∈ Set.Icc lo hi)
    (hzero : μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0) :
    Tendsto
      (fun x' => μ.real (matchingSection (matchingSet f W) x' ∩ Set.Icc lo hi))
      (𝓝[Set.Icc lo hi] x)
      (𝓝 (μ.real (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi))) := by
  set D := Set.Icc lo hi
  set M : ℝ → Set ℝ := fun t => matchingSection (matchingSet f W) t ∩ D
  have hsd := tendsto_measureReal_symmDiff_matchingSection hf_cont hW_cont hx hzero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsd
  filter_upwards [self_mem_nhdsWithin] with x' hx'
  rw [Real.norm_eq_abs]
  have hMx : MeasurableSet (M x) :=
    measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx) hW_cont
  have hMx' : MeasurableSet (M x') :=
    measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx') hW_cont
  have hμx : μ (M x) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  have hμx' : μ (M x') ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  exact abs_measureReal_sub_le_measureReal_symmDiff' hMx'.nullMeasurableSet hMx.nullMeasurableSet hμx' hμx

private lemma slope_f_bound_on_Icc
    {f f_1 : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Set.Ioo lo hi, ∀ x' ∈ Set.Ioo lo hi, x' ≠ x → ∀ y ∈ Set.Icc lo hi,
        ‖slope (fun s => f s y) x x'‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf1_cont
  refine ⟨max C 0, le_max_right _ _, fun x hx x' hx' hne_x y hy => ?_⟩
  have hslope_eq : ∀ {a b : ℝ}, a < b → a ∈ Set.Ioo lo hi → b ∈ Set.Ioo lo hi →
      ∃ c ∈ Set.Icc lo hi, slope (fun s => f s y) a b = f_1 c y := by
    intro a b hab ha hb
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioo lo hi := fun t ht =>
      ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
    have hd_on : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => f s y) (f_1 t y) t :=
      fun t ht => hf_deriv t (hIcc_sub ht) y hy
    have hcont_ab : ContinuousOn (fun s => f s y) (Set.Icc a b) := fun t ht =>
      (hd_on t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => f s y) (fun s => f_1 s y)
      hab hcont_ab (fun t ht => hd_on t (Set.Ioo_subset_Icc_self ht))
    refine ⟨c, ?_, ?_⟩
    · exact Set.Ioo_subset_Icc_self (hIcc_sub (Set.Ioo_subset_Icc_self hc))
    · rw [slope_def_field, hc_eq]
  rcases lt_or_gt_of_ne hne_x with hlt | hgt
  · obtain ⟨c, hc, hce⟩ := hslope_eq hlt hx' hx
    rw [slope_comm] at hce
    rw [hce]
    exact (hC (c, y) ⟨hc, hy⟩).trans (le_max_left _ _)
  · obtain ⟨c, hc, hce⟩ := hslope_eq hgt hx hx'
    rw [hce]
    exact (hC (c, y) ⟨hc, hy⟩).trans (le_max_left _ _)

private lemma tendsto_slope_integral_fixed_section
    {f f_1 : ℝ → ℝ → ℝ} (μ : Measure ℝ) {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hx : x ∈ Set.Ioo lo hi)
    (C : ℝ) (hC_bound : ∀ x₀ ∈ Set.Ioo lo hi, ∀ x' ∈ Set.Ioo lo hi, x' ≠ x₀ →
      ∀ y ∈ Set.Icc lo hi, ‖slope (fun s => f s y) x₀ x'‖ ≤ C) :
    Tendsto
      (fun x' => ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi,
        slope (fun s => f s y) x x' ∂μ)
      (𝓝[≠] x)
      (𝓝 (∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ)) := by
  set D := Set.Icc lo hi
  set Mx := matchingSection (matchingSet f W) x ∩ D
  have : IsFiniteMeasure (μ.restrict Mx) :=
    isFiniteMeasure_of_le (μ.restrict D) (Measure.restrict_mono Set.inter_subset_right le_rfl)
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨C, ?_⟩ ?_
  · have hIoo_mem : Set.Ioo lo hi ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    filter_upwards [hIoo_mem, self_mem_nhdsWithin] with x' hx' _
    have hf_cont_x' : ContinuousOn (fun y => f x' y) D :=
      continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx')
    have hf_cont_x : ContinuousOn (fun y => f x y) D :=
      continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx)
    have hcont_slope : ContinuousOn (fun y => slope (fun s => f s y) x x') D := by
      simp_rw [slope_def_field]
      exact (hf_cont_x'.sub hf_cont_x).div_const _
    exact (continuousOn_Icc_integrableOn hcont_slope).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Set.inter_subset_right le_rfl)
  · have hIoo_mem : Set.Ioo lo hi ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    filter_upwards [hIoo_mem, self_mem_nhdsWithin] with x' hx' hne
    rw [ae_restrict_iff' (measurableSet_matchingSection_inter f W
      (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx)) hW_cont)]
    exact Eventually.of_forall fun y hy => hC_bound x hx x' hx' hne y hy.2
  · rw [ae_restrict_iff' (measurableSet_matchingSection_inter f W
      (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx)) hW_cont)]
    exact Eventually.of_forall fun y hy => (hf_deriv x hx y hy.2).tendsto_slope

private lemma tendsto_slope_integral_moving_section
    {f f_1 : ℝ → ℝ → ℝ} (μ : Measure ℝ) {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hx : x ∈ Set.Ioo lo hi)
    (hzero : μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0)
    (C : ℝ)
    (hC_bound : ∀ x₀ ∈ Set.Ioo lo hi, ∀ x' ∈ Set.Ioo lo hi, x' ≠ x₀ →
      ∀ y ∈ Set.Icc lo hi, ‖slope (fun s => f s y) x₀ x'‖ ≤ C) :
    Tendsto
      (fun x' => ∫ y in matchingSection (matchingSet f W) x' ∩ Set.Icc lo hi,
        slope (fun s => f s y) x x' ∂μ)
      (𝓝[≠] x)
      (𝓝 (∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ)) := by
  set D := Set.Icc lo hi
  set M : ℝ → Set ℝ := fun t => matchingSection (matchingSet f W) t ∩ D
  have hsd_sub : ∀ x', symmDiff (M x') (M x) ⊆ D := fun x' _ hz => by
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
  have hfixed := tendsto_slope_integral_fixed_section μ hf_cont hf_deriv hW_cont hx C hC_bound
  have hsd_nhds : Tendsto (fun x' => μ.real (symmDiff (M x') (M x))) (𝓝[≠] x) (𝓝 0) := by
    have hD_sub : 𝓝[≠] x ≤ 𝓝[D] x :=
      nhdsWithin_le_iff.2 (mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self))
    exact (tendsto_measureReal_symmDiff_matchingSection hf_cont hW_cont
      (Set.Ioo_subset_Icc_self hx) hzero).mono_left hD_sub
  have hdiff_zero :
      Tendsto
        (fun x' => (∫ y in M x', slope (fun s => f s y) x x' ∂μ) -
          ∫ y in M x, slope (fun s => f s y) x x' ∂μ)
        (𝓝[≠] x) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hsd_nhds.const_mul C)
    have hIoo_mem : Set.Ioo lo hi ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    filter_upwards [hIoo_mem, self_mem_nhdsWithin] with x' hx' hne
    have hMx : MeasurableSet (M x) := measurableSet_matchingSection_inter f W
      (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx)) hW_cont
    have hMx' : MeasurableSet (M x') := measurableSet_matchingSection_inter f W
      (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx')) hW_cont
    have hslope_int : IntegrableOn (fun y => slope (fun s => f s y) x x') D μ := by
      simp_rw [slope_def_field]
      exact continuousOn_Icc_integrableOn
        (((continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx')).sub
          (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx))).div_const _)
    have h1 : ∫ y in M x', slope (fun s => f s y) x x' ∂μ =
        ∫ y in D, (M x').indicator (fun y => slope (fun s => f s y) x x') y ∂μ := by
      rw [setIntegral_indicator hMx', Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    have h2 : ∫ y in M x, slope (fun s => f s y) x x' ∂μ =
        ∫ y in D, (M x).indicator (fun y => slope (fun s => f s y) x x') y ∂μ := by
      rw [setIntegral_indicator hMx, Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    rw [h1, h2, ← integral_sub (hslope_int.indicator hMx') (hslope_int.indicator hMx)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h_const_int : IntegrableOn (fun _ : ℝ => C) D μ :=
      integrableOn_const measure_Icc_lt_top.ne
    have hsd_ind_int : IntegrableOn ((symmDiff (M x') (M x)).indicator (fun _ => C)) D μ :=
      h_const_int.indicator (hMx'.symmDiff hMx)
    have h_ae_le : ∀ᵐ y ∂(μ.restrict D),
        ‖(M x').indicator (fun y => slope (fun s => f s y) x x') y -
          (M x).indicator (fun y => slope (fun s => f s y) x x') y‖ ≤
          (symmDiff (M x') (M x)).indicator (fun _ => C) y := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun y hyD => ?_
      have hbd : ‖slope (fun s => f s y) x x'‖ ≤ C := hC_bound x hx x' hx' hne y hyD
      by_cases h1 : y ∈ M x' <;> by_cases h2 : y ∈ M x
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]; simpa [Real.norm_eq_abs] using hbd
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]; simpa [Real.norm_eq_abs] using hbd
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]
    have h_int_le := integral_mono_ae ((hslope_int.indicator hMx').sub (hslope_int.indicator hMx)).norm
      hsd_ind_int h_ae_le
    refine h_int_le.trans_eq ?_
    rw [setIntegral_indicator (hMx'.symmDiff hMx),
      Set.inter_eq_self_of_subset_right (hsd_sub x'), setIntegral_const, smul_eq_mul, mul_comm]
  have hcomb : (fun x' => ∫ y in M x', slope (fun s => f s y) x x' ∂μ) =
      (fun x' => ((∫ y in M x', slope (fun s => f s y) x x' ∂μ) -
          ∫ y in M x, slope (fun s => f s y) x x' ∂μ) +
        ∫ y in M x, slope (fun s => f s y) x x' ∂μ) := by
    ext x'; ring
  rw [hcomb]
  simpa [M, D] using hdiff_zero.add hfixed

/-- **Envelope Theorem (Bellman Value Derivative)**:
At any interior type `x ∈ (lo, hi)` where the zero-surplus indifference set
`{y ∈ [lo, hi] | surplus f W x y = 0}` has `μ`-measure zero, `W` is differentiable at `x` with
`W'(x) = (κ * ∫ y in M(x) ∩ [lo, hi], f_1 x y ∂μ) / (r + κ * μ.real (M(x) ∩ [lo, hi]))`. -/
theorem bellman_hasDerivAt {p : SearchParams} {f f_1 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hx : x ∈ Set.Ioo lo hi)
    (hzero : μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0) :
    HasDerivAt W (bellmanDerivExpr p f f_1 μ W lo hi x) x := by
  set D := Set.Icc lo hi
  set M : ℝ → Set ℝ := fun t => matchingSection (matchingSet f W) t ∩ D
  obtain ⟨C, _, hC_bound⟩ := slope_f_bound_on_Icc hf1_cont hf_deriv
  have hfixed := tendsto_slope_integral_fixed_section μ hf_cont hf_deriv hW_cont hx C hC_bound
  have hmoving := tendsto_slope_integral_moving_section μ hf_cont hf_deriv hW_cont hx hzero
    C hC_bound
  have hmeas := tendsto_measureReal_matchingSection μ hf_cont hW_cont (Set.Ioo_subset_Icc_self hx) hzero
  have hD_le_NE : 𝓝[≠] x ≤ 𝓝[D] x :=
    nhdsWithin_le_iff.2 (mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self))
  have hfixed_q :
      Tendsto
        (fun x' => (p.kappa * ∫ y in M x, slope (fun s => f s y) x x' ∂μ) /
          (p.r + p.kappa * μ.real (M x)))
        (𝓝[≠] x) (𝓝 (bellmanDerivExpr p f f_1 μ W lo hi x)) :=
    (tendsto_const_nhds.mul hfixed).div_const _
  have hmoving_q :
      Tendsto
        (fun x' => (p.kappa * ∫ y in M x', slope (fun s => f s y) x x' ∂μ) /
          (p.r + p.kappa * μ.real (M x')))
        (𝓝[≠] x) (𝓝 (bellmanDerivExpr p f f_1 μ W lo hi x)) :=
    (tendsto_const_nhds.mul hmoving).div
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (hmeas.mono_left hD_le_NE)))
      (bellmanDerivExpr_denom_pos p μ (M x)).ne'
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨?_, ?_⟩
  · have hlt_le_NE : 𝓝[<] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ h => ne_of_lt h
    have hIoo_mem : Set.Ioo lo hi ∈ 𝓝[<] x := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hmoving_q.mono_left hlt_le_NE)
      (hfixed_q.mono_left hlt_le_NE) ?_ ?_
    · filter_upwards [hIoo_mem, self_mem_nhdsWithin] with x' hx' (hx'_lt : x' < x)
      have hup := bellman_sub_upper_bound hf_cont hW_cont hBell (Set.Ioo_subset_Icc_self hx)
        (Set.Ioo_subset_Icc_self hx')
      have hsub_pos : 0 < x - x' := sub_pos.2 hx'_lt
      have hden_pos : 0 < p.r + p.kappa * μ.real (M x') := bellmanDerivExpr_denom_pos p μ (M x')
      have hneg2 : ∫ y in M x', slope (fun s => f s y) x x' ∂μ =
          (∫ y in M x', (f x y - f x' y) ∂μ) / (x - x') := by
        rw [← integral_div]
        congr 1; ext y; rw [slope_def_field, ← neg_div_neg_eq]; congr 1 <;> ring
      have h1 : p.kappa * ∫ y in M x', (f x y - f x' y) ∂μ ≤
          (p.r + p.kappa * μ.real (M x')) * (W x - W x') := by
        have : ∫ y in M x', (f x y - f x' y) ∂μ = - ∫ y in M x', (f x' y - f x y) ∂μ := by
          rw [← integral_neg]; congr 1; ext y; ring
        rw [this]; linarith
      have h_eq : (W x' - W x) / (x' - x) = (W x - W x') / (x - x') := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [slope_def_field, hneg2, h_eq, div_le_div_iff₀ hden_pos hsub_pos, mul_assoc,
        div_mul_cancel₀ _ hsub_pos.ne']
      linarith
    · filter_upwards [hIoo_mem, self_mem_nhdsWithin] with x' hx' (hx'_lt : x' < x)
      have hlo_b := bellman_sub_lower_bound hf_cont hW_cont hBell (Set.Ioo_subset_Icc_self hx)
        (Set.Ioo_subset_Icc_self hx')
      have hsub_pos : 0 < x - x' := sub_pos.2 hx'_lt
      have hden_pos : 0 < p.r + p.kappa * μ.real (M x) := bellmanDerivExpr_denom_pos p μ (M x)
      have hneg2 : ∫ y in M x, slope (fun s => f s y) x x' ∂μ =
          (∫ y in M x, (f x y - f x' y) ∂μ) / (x - x') := by
        rw [← integral_div]
        congr 1; ext y; rw [slope_def_field, ← neg_div_neg_eq]; congr 1 <;> ring
      have h1 : (p.r + p.kappa * μ.real (M x)) * (W x - W x') ≤
          p.kappa * ∫ y in M x, (f x y - f x' y) ∂μ := by
        have : ∫ y in M x, (f x y - f x' y) ∂μ = - ∫ y in M x, (f x' y - f x y) ∂μ := by
          rw [← integral_neg]; congr 1; ext y; ring
        rw [this]; linarith
      have h_eq : (W x' - W x) / (x' - x) = (W x - W x') / (x - x') := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [slope_def_field, hneg2, h_eq, div_le_div_iff₀ hsub_pos hden_pos, mul_assoc,
        div_mul_cancel₀ _ hsub_pos.ne']
      linarith
  · have hgt_le_NE : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ h => ne_of_gt h
    have hIoo_mem : Set.Ioo lo hi ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hfixed_q.mono_left hgt_le_NE)
      (hmoving_q.mono_left hgt_le_NE) ?_ ?_
    · filter_upwards [hIoo_mem, self_mem_nhdsWithin] with x' hx' (hx'_gt : x < x')
      have hlo_b := bellman_sub_lower_bound hf_cont hW_cont hBell (Set.Ioo_subset_Icc_self hx)
        (Set.Ioo_subset_Icc_self hx')
      have hsub_pos : 0 < x' - x := sub_pos.2 hx'_gt
      have hden_pos : 0 < p.r + p.kappa * μ.real (M x) := bellmanDerivExpr_denom_pos p μ (M x)
      have hsl : ∫ y in M x, slope (fun s => f s y) x x' ∂μ =
          (∫ y in M x, (f x' y - f x y) ∂μ) / (x' - x) := by
        rw [← integral_div]
        congr 1; ext y; rw [slope_def_field]
      rw [slope_def_field, hsl, div_le_div_iff₀ hden_pos hsub_pos, mul_assoc,
        div_mul_cancel₀ _ hsub_pos.ne']
      linarith
    · filter_upwards [hIoo_mem, self_mem_nhdsWithin] with x' hx' (hx'_gt : x < x')
      have hup := bellman_sub_upper_bound hf_cont hW_cont hBell (Set.Ioo_subset_Icc_self hx)
        (Set.Ioo_subset_Icc_self hx')
      have hsub_pos : 0 < x' - x := sub_pos.2 hx'_gt
      have hden_pos : 0 < p.r + p.kappa * μ.real (M x') := bellmanDerivExpr_denom_pos p μ (M x')
      have hsl : ∫ y in M x', slope (fun s => f s y) x x' ∂μ =
          (∫ y in M x', (f x' y - f x y) ∂μ) / (x' - x) := by
        rw [← integral_div]
        congr 1; ext y; rw [slope_def_field]
      rw [slope_def_field, hsl, div_le_div_iff₀ hsub_pos hden_pos, mul_assoc,
        div_mul_cancel₀ _ hsub_pos.ne']
      linarith

/-- Envelope theorem written explicitly in terms of `ρ = α / (r + δ)` and `(μ ...).toReal`. -/
theorem bellman_hasDerivAt_rho {p : SearchParams} {f f_1 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hx : x ∈ Set.Ioo lo hi)
    (hzero : μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0) :
    HasDerivAt W
      ((rho p * ∫ y in matchingSection (matchingSet f W) x ∩ Set.Icc lo hi, f_1 x y ∂μ) /
        (2 * p.r + rho p * (μ (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)).toReal))
      x := by
  rw [← bellmanDerivExpr_eq_rho]
  exact bellman_hasDerivAt hf_cont hf1_cont hf_deriv hW_cont hBell hx hzero

/-- When `μ` is supported on `[lo, hi]`, the envelope formula drops the `∩ [lo, hi]` intersection. -/
theorem bellman_hasDerivAt_rho_of_restrict {p : SearchParams} {f f_1 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hsupp : μ (Set.Icc lo hi)ᶜ = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hx : x ∈ Set.Ioo lo hi)
    (hzero : μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0) :
    HasDerivAt W
      ((rho p * ∫ y in matchingSection (matchingSet f W) x, f_1 x y ∂μ) /
        (2 * p.r + rho p * (μ (matchingSection (matchingSet f W) x)).toReal))
      x := by
  rw [← bellmanDerivExpr_eq_rho_of_restrict p f f_1 μ W lo hi x hsupp]
  exact bellman_hasDerivAt hf_cont hf1_cont hf_deriv hW_cont hBell hx hzero

lemma bellmanDerivExpr_continuousWithinAt {p : SearchParams} {f f_1 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hx : x ∈ Set.Icc lo hi)
    (hzero : μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0) :
    ContinuousWithinAt (bellmanDerivExpr p f f_1 μ W lo hi) (Set.Icc lo hi) x := by
  set D := Set.Icc lo hi
  set M : ℝ → Set ℝ := fun t => matchingSection (matchingSet f W) t ∩ D
  have hsd_sub : ∀ x', symmDiff (M x') (M x) ⊆ D := fun x' _ hz => by
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf1_cont
  set C₀ := max C 0
  have hMx : MeasurableSet (M x) :=
    measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx) hW_cont
  have hsd := tendsto_measureReal_symmDiff_matchingSection hf_cont hW_cont hx hzero
  have hmeas := tendsto_measureReal_matchingSection μ hf_cont hW_cont hx hzero
  have hfixed :
      Tendsto (fun x' => ∫ y in M x, f_1 x' y ∂μ) (𝓝[D] x) (𝓝 (∫ y in M x, f_1 x y ∂μ)) := by
    have : IsFiniteMeasure (μ.restrict (M x)) :=
      isFiniteMeasure_of_le (μ.restrict D) (Measure.restrict_mono Set.inter_subset_right le_rfl)
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨C₀, ?_⟩ ?_
    · filter_upwards [self_mem_nhdsWithin] with x' hx'
      exact (continuousOn_Icc_integrableOn (continuousOn_uncurry_fst hf1_cont hx')).mono_set
        Set.inter_subset_right |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x' hx'
      rw [ae_restrict_iff' hMx]
      exact Eventually.of_forall fun y hy => (hC (x', y) ⟨hx', hy.2⟩).trans (le_max_left _ _)
    · rw [ae_restrict_iff' hMx]
      refine Eventually.of_forall fun y hy => ?_
      have hcont_t : ContinuousOn (fun t => f_1 t y) D :=
        hf1_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hy.2⟩)
      exact hcont_t x hx
  have hdiff_zero :
      Tendsto (fun x' => (∫ y in M x', f_1 x' y ∂μ) - ∫ y in M x, f_1 x' y ∂μ)
        (𝓝[D] x) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hsd.const_mul C₀)
    filter_upwards [self_mem_nhdsWithin] with x' hx'
    have hMx' : MeasurableSet (M x') :=
      measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx') hW_cont
    have hf1_int : IntegrableOn (fun y => f_1 x' y) D μ :=
      continuousOn_Icc_integrableOn (continuousOn_uncurry_fst hf1_cont hx')
    have h1 : ∫ y in M x', f_1 x' y ∂μ = ∫ y in D, (M x').indicator (f_1 x') y ∂μ := by
      rw [setIntegral_indicator hMx', Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    have h2 : ∫ y in M x, f_1 x' y ∂μ = ∫ y in D, (M x).indicator (f_1 x') y ∂μ := by
      rw [setIntegral_indicator hMx, Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    rw [h1, h2, ← integral_sub (hf1_int.indicator hMx') (hf1_int.indicator hMx)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h_const_int : IntegrableOn (fun _ : ℝ => C₀) D μ :=
      integrableOn_const measure_Icc_lt_top.ne
    have hsd_ind_int : IntegrableOn ((symmDiff (M x') (M x)).indicator (fun _ => C₀)) D μ :=
      h_const_int.indicator (hMx'.symmDiff hMx)
    have h_ae_le : ∀ᵐ y ∂(μ.restrict D),
        ‖(M x').indicator (f_1 x') y - (M x).indicator (f_1 x') y‖ ≤
          (symmDiff (M x') (M x)).indicator (fun _ => C₀) y := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun y hyD => ?_
      have hbd : ‖f_1 x' y‖ ≤ C₀ := (hC (x', y) ⟨hx', hyD⟩).trans (le_max_left _ _)
      by_cases h1 : y ∈ M x' <;> by_cases h2 : y ∈ M x
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]; simpa [Real.norm_eq_abs] using hbd
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]; simpa [Real.norm_eq_abs] using hbd
      · simp [Set.indicator, Set.mem_symmDiff, h1, h2]
    refine (integral_mono_ae ((hf1_int.indicator hMx').sub (hf1_int.indicator hMx)).norm
      hsd_ind_int h_ae_le).trans_eq ?_
    rw [setIntegral_indicator (hMx'.symmDiff hMx),
      Set.inter_eq_self_of_subset_right (hsd_sub x'), setIntegral_const, smul_eq_mul, mul_comm]
  have hint_t :
      Tendsto (fun x' => ∫ y in M x', f_1 x' y ∂μ) (𝓝[D] x) (𝓝 (∫ y in M x, f_1 x y ∂μ)) := by
    have hcomb : (fun x' => ∫ y in M x', f_1 x' y ∂μ) =
        (fun x' => ((∫ y in M x', f_1 x' y ∂μ) - ∫ y in M x, f_1 x' y ∂μ) +
          ∫ y in M x, f_1 x' y ∂μ) := by
      ext x'; ring
    rw [hcomb]
    simpa using hdiff_zero.add hfixed
  unfold bellmanDerivExpr
  exact (tendsto_const_nhds.mul hint_t).div
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hmeas))
    (bellmanDerivExpr_denom_pos p μ (M x)).ne'

lemma bellmanDerivExpr_continuousOn {p : SearchParams} {f f_1 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hzero : ∀ x ∈ Set.Ioo lo hi, μ {y ∈ Set.Icc lo hi | surplus f W x y = 0} = 0) :
    ContinuousOn (bellmanDerivExpr p f f_1 μ W lo hi) (Set.Ioo lo hi) := fun x hx =>
  (bellmanDerivExpr_continuousWithinAt hf_cont hf1_cont hW_cont
    (Set.Ioo_subset_Icc_self hx) (hzero x hx)).mono Set.Ioo_subset_Icc_self

/-! ## Integration by Parts (Fubini) & Single-Crossing Envelope Inequalities -/

private noncomputable def crossingKernel (μ : Measure ℝ) (M₀ : Set ℝ) (x t : ℝ) : ℝ :=
  if x < t then μ.real (M₀ ∩ Set.Ioi t)
  else if t < x then - μ.real (M₀ ∩ Set.Iio t)
  else 0

private lemma measurable_crossingKernel (μ : Measure ℝ) (M₀ : Set ℝ) (x : ℝ)
    (hM₀ : μ M₀ ≠ ⊤) :
    Measurable (crossingKernel μ M₀ x) := by
  have h1 : Antitone (fun t => μ.real (M₀ ∩ Set.Ioi t)) := fun a b hab =>
    measureReal_mono (Set.inter_subset_inter_right _ (Set.Ioi_subset_Ioi hab))
      (ne_top_of_le_ne_top hM₀ (measure_mono Set.inter_subset_left))
  have h2 : Monotone (fun t => μ.real (M₀ ∩ Set.Iio t)) := fun a b hab =>
    measureReal_mono (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hab))
      (ne_top_of_le_ne_top hM₀ (measure_mono Set.inter_subset_left))
  unfold crossingKernel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) h1.measurable ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) h2.measurable.neg
    measurable_const

private lemma volume_Ioo_lt_top {lo hi : ℝ} : volume (Set.Ioo lo hi) < ⊤ := by
  simp [Real.volume_Ioo]

private lemma fubini_f1_diff_eq
    {f_1 f_12 : ℝ → ℝ → ℝ} (μ : Measure ℝ) {lo hi x s : ℝ} {M₀ : Set ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hM₀_meas : MeasurableSet M₀) (hM₀_sub : M₀ ⊆ Set.Icc lo hi)
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hx : x ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi) :
    ∫ z in M₀, (f_1 s z - f_1 s x) ∂μ =
      ∫ t in Set.Ioo lo hi, f_12 s t * crossingKernel μ M₀ x t ∂volume := by
  set D := Set.Icc lo hi
  set I := Set.Ioo lo hi
  have hsD : s ∈ D := Set.Ioo_subset_Icc_self hs
  have hxD : x ∈ D := Set.Ioo_subset_Icc_self hx
  have hf1_s_cont : ContinuousOn (f_1 s) D := continuousOn_uncurry_fst hf1_cont hsD
  have hf12_s_cont : ContinuousOn (f_12 s) D := continuousOn_uncurry_fst hf12_cont hsD
  have h_ftc : ∀ z ∈ D, f_1 s z - f_1 s x =
      ∫ t in I, (if x < t ∧ t < z then f_12 s t
        else if z < t ∧ t < x then - f_12 s t else 0) ∂volume := by
    intro z hz
    rcases lt_trichotomy x z with hxz | rfl | hzx
    · have h_sub_Ioo : Set.Ioo x z ⊆ I := fun t ht =>
        ⟨lt_trans hx.1 ht.1, lt_of_lt_of_le ht.2 hz.2⟩
      have h_sub_D : Set.Icc x z ⊆ D := Set.Icc_subset_Icc hxD.1 hz.2
      have hint : IntervalIntegrable (f_12 s) volume x z :=
        (hf12_s_cont.mono h_sub_D).intervalIntegrable_of_Icc hxz.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxz.le
        (hf1_s_cont.mono h_sub_D) (fun t ht => hf1_deriv t (h_sub_Ioo ht) s hs) hint
      have h_eq : (∫ t in I, (if x < t ∧ t < z then f_12 s t
            else if z < t ∧ t < x then - f_12 s t else 0) ∂volume) =
          ∫ t in I ∩ Set.Ioo x z, f_12 s t ∂volume := by
        rw [← setIntegral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
        by_cases h1 : x < t ∧ t < z
        · simp [h1]
        · have h2 : ¬ (z < t ∧ t < x) := fun ⟨hzt, htx⟩ => (hxz.trans hzt).not_gt htx
          simp [h1, h2]
      rw [h_eq, Set.inter_eq_self_of_subset_right h_sub_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hxz.le, hftc]
    · have h0 : (fun t => if x < t ∧ t < x then f_12 s t
          else if x < t ∧ t < x then - f_12 s t else 0) = fun _ => 0 := by
        ext t
        have hxt : ¬ (x < t ∧ t < x) := fun ⟨h1, h2⟩ => h1.not_gt h2
        simp [hxt]
      rw [sub_self, h0, integral_zero]
    · have h_sub_Ioo : Set.Ioo z x ⊆ I := fun t ht =>
        ⟨lt_of_le_of_lt hz.1 ht.1, lt_trans ht.2 hx.2⟩
      have h_sub_D : Set.Icc z x ⊆ D := Set.Icc_subset_Icc hz.1 hxD.2
      have hint : IntervalIntegrable (f_12 s) volume z x :=
        (hf12_s_cont.mono h_sub_D).intervalIntegrable_of_Icc hzx.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzx.le
        (hf1_s_cont.mono h_sub_D) (fun t ht => hf1_deriv t (h_sub_Ioo ht) s hs) hint
      have h_eq : (∫ t in I, (if x < t ∧ t < z then f_12 s t
            else if z < t ∧ t < x then - f_12 s t else 0) ∂volume) =
          - ∫ t in Set.Ioo z x, f_12 s t ∂volume := by
        have h_sub_eq : ∫ t in I, (if x < t ∧ t < z then f_12 s t
            else if z < t ∧ t < x then - f_12 s t else 0) ∂volume =
            ∫ t in I ∩ Set.Ioo z x, (- f_12 s t) ∂volume := by
          rw [← setIntegral_indicator measurableSet_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
          by_cases h2 : z < t ∧ t < x
          · have h1 : ¬ (x < t ∧ t < z) := fun ⟨hxt, htz⟩ => (hzx.trans hxt).not_gt htz
            simp [h1, h2]
          · have h1 : ¬ (x < t ∧ t < z) := fun ⟨hxt, htz⟩ => (hzx.trans hxt).not_gt htz
            simp [h1, h2]
        rw [h_sub_eq, Set.inter_eq_self_of_subset_right h_sub_Ioo, integral_neg]
      rw [h_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hzx.le, hftc]
      ring
  have : IsFiniteMeasure (μ.restrict M₀) :=
    isFiniteMeasure_of_le (μ.restrict D) (Measure.restrict_mono hM₀_sub le_rfl)
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let ksign : ℝ × ℝ → ℝ := fun p =>
    if x < p.2 ∧ p.2 < p.1 then 1 else if p.1 < p.2 ∧ p.2 < x then -1 else 0
  let F : ℝ × ℝ → ℝ := fun p => f_12 s p.2 * ksign p
  have hF_eq : ∀ p : ℝ × ℝ, F p = if x < p.2 ∧ p.2 < p.1 then f_12 s p.2
      else if p.1 < p.2 ∧ p.2 < x then - f_12 s p.2 else 0 := fun p => by
    dsimp [F, ksign]
    by_cases h1 : x < p.2 ∧ p.2 < p.1
    · simp [h1]
    · by_cases h2 : p.1 < p.2 ∧ p.2 < x <;> simp [h1, h2]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf12_s_cont
  have hksign_meas : Measurable ksign := by
    dsimp [ksign]
    refine Measurable.ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
      measurable_const ?_
    exact Measurable.ite
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
      measurable_const measurable_const
  have hf12_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ => f_12 s p.2)
      ((μ.restrict M₀).prod (volume.restrict I)) :=
    ((hf12_s_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hF_aesm : AEStronglyMeasurable F ((μ.restrict M₀).prod (volume.restrict I)) :=
    hf12_aesm.mul hksign_meas.aestronglyMeasurable
  have hF_int : Integrable F ((μ.restrict M₀).prod (volume.restrict I)) := by
    refine ⟨hF_aesm, HasFiniteIntegral.of_bounded (C := max C 0) ?_⟩
    have h_snd_ae : ∀ᵐ p : ℝ × ℝ ∂((μ.restrict M₀).prod (volume.restrict I)), p.2 ∈ I :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h_snd_ae] with p hpI
    have hbd : ‖f_12 s p.2‖ ≤ max C 0 :=
      (hC p.2 (Set.Ioo_subset_Icc_self hpI)).trans (le_max_left _ _)
    rw [Real.norm_eq_abs] at hbd
    dsimp [F, ksign]
    rw [abs_mul]
    by_cases h1 : x < p.2 ∧ p.2 < p.1
    · simpa [h1] using hbd
    · by_cases h2 : p.1 < p.2 ∧ p.2 < x <;> simp [h1, h2, hbd]
  have hLHS : ∫ z in M₀, (f_1 s z - f_1 s x) ∂μ =
      ∫ z, ∫ t, F (z, t) ∂(volume.restrict I) ∂(μ.restrict M₀) := by
    refine setIntegral_congr_fun hM₀_meas fun z hz => ?_
    rw [h_ftc z (hM₀_sub hz)]
    congr 1; ext t; exact (hF_eq (z, t)).symm
  have hRHS : ∫ t in I, f_12 s t * crossingKernel μ M₀ x t ∂volume =
      ∫ t, ∫ z, F (z, t) ∂(μ.restrict M₀) ∂(volume.restrict I) := by
    have h_ae_ne : ∀ᵐ t ∂(volume.restrict I), t ≠ x := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have h_null : ({x} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton x
      filter_upwards [h_null] with t ht _
      exact ht
    refine integral_congr_ae ?_
    filter_upwards [h_ae_ne] with t htx
    rcases lt_or_gt_of_ne htx with htx_lt | hxt_lt
    · have h_fun : (fun z => F (z, t)) = (Set.Iio t).indicator (fun _ => - f_12 s t) := by
        ext z
        rw [hF_eq (z, t)]
        have h1 : ¬ (x < t ∧ t < z) := fun h => htx_lt.not_gt h.1
        by_cases hzt : z < t
        · simp [h1, hzt, htx_lt]
        · simp [h1, hzt]
      rw [h_fun, setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
      unfold crossingKernel
      have h1 : ¬ x < t := not_lt.2 htx_lt.le
      simp only [h1, ↓reduceIte, htx_lt]
      ring
    · have h_fun : (fun z => F (z, t)) = (Set.Ioi t).indicator (fun _ => f_12 s t) := by
        ext z
        rw [hF_eq (z, t)]
        by_cases htz : t < z
        · simp [hxt_lt, htz]
        · have h2 : ¬ (z < t ∧ t < x) := fun h => hxt_lt.not_gt h.2
          simp [htz, h2]
      rw [h_fun, setIntegral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]
      unfold crossingKernel
      simp only [hxt_lt, ↓reduceIte]
      ring
  rw [hLHS, integral_integral_swap hF_int, ← hRHS]

private lemma lspm_cross_deriv_ratio {f_1 f_12 : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hf1_lspm : LogSupermodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    {y₀ s x : ℝ} (hy₀ : y₀ ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi) (hx : x ∈ Set.Ioo lo hi)
    (hy₀s : y₀ ≤ s) :
    f_1 s x * f_12 y₀ x ≤ f_1 y₀ x * f_12 s x := by
  have h_ev : ∀ᶠ t in 𝓝[>] x,
      slope (f_1 y₀) x t * f_1 s x ≤ f_1 y₀ x * slope (f_1 s) x t := by
    have hIoo : Set.Ioo lo hi ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    filter_upwards [hIoo, self_mem_nhdsWithin] with t ht (hxt : x < t)
    have h_prod := hf1_lspm.2 hy₀ hs hy₀s hx ht hxt.le
    have h_sub : (f_1 y₀ t - f_1 y₀ x) * f_1 s x ≤ f_1 y₀ x * (f_1 s t - f_1 s x) := by linarith
    have htx_pos : 0 < t - x := sub_pos.2 hxt
    rw [slope_def_field, slope_def_field]
    have hdiv := div_le_div_of_nonneg_right h_sub htx_pos.le
    simpa [div_mul_eq_mul_div, mul_div_assoc] using hdiv
  have h_lim1 : Tendsto (fun t => slope (f_1 y₀) x t * f_1 s x) (𝓝[>] x)
      (𝓝 (f_12 y₀ x * f_1 s x)) :=
    ((hf1_deriv x hx y₀ hy₀).tendsto_slope.mono_left (nhdsWithin_mono x fun _ h => ne_of_gt h)).mul
      tendsto_const_nhds
  have h_lim2 : Tendsto (fun t => f_1 y₀ x * slope (f_1 s) x t) (𝓝[>] x)
      (𝓝 (f_1 y₀ x * f_12 s x)) :=
    tendsto_const_nhds.mul
      ((hf1_deriv x hx s hs).tendsto_slope.mono_left (nhdsWithin_mono x fun _ h => ne_of_gt h))
  have hle := le_of_tendsto_of_tendsto h_lim1 h_lim2 h_ev
  linarith

private lemma lsub_cross_deriv_ratio {f_1 f_12 : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hf1_lsub : LogSubmodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    {y₀ s x : ℝ} (hy₀ : y₀ ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi) (hx : x ∈ Set.Ioo lo hi)
    (hy₀s : y₀ ≤ s) :
    (-f_12 y₀ x) * f_1 s x ≤ f_1 y₀ x * (-f_12 s x) := by
  have h_ev : ∀ᶠ t in 𝓝[<] x,
      (- slope (f_1 y₀) x t) * f_1 s x ≤ f_1 y₀ x * (- slope (f_1 s) x t) := by
    have hIoo : Set.Ioo lo hi ∈ 𝓝[<] x := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    filter_upwards [hIoo, self_mem_nhdsWithin] with t ht (htx : t < x)
    have h_prod := hf1_lsub.2 hy₀ hs hy₀s ht hx htx.le
    have h_sub : (f_1 y₀ t - f_1 y₀ x) * f_1 s x ≤ f_1 y₀ x * (f_1 s t - f_1 s x) := by linarith
    have hxt_pos : 0 < x - t := sub_pos.2 htx
    have hdiv := div_le_div_of_nonneg_right h_sub hxt_pos.le
    have h1 : (f_1 y₀ t - f_1 y₀ x) * f_1 s x / (x - t) = (- slope (f_1 y₀) x t) * f_1 s x := by
      rw [slope_def_field, ← neg_div_neg_eq]; ring
    have h2 : f_1 y₀ x * (f_1 s t - f_1 s x) / (x - t) = f_1 y₀ x * (- slope (f_1 s) x t) := by
      rw [slope_def_field, ← neg_div_neg_eq]; ring
    rwa [h1, h2] at hdiv
  have h_lim1 : Tendsto (fun t => (- slope (f_1 y₀) x t) * f_1 s x) (𝓝[<] x)
      (𝓝 ((-f_12 y₀ x) * f_1 s x)) :=
    ((hf1_deriv x hx y₀ hy₀).tendsto_slope.mono_left
      (nhdsWithin_mono x fun _ h => ne_of_lt h)).neg.mul tendsto_const_nhds
  have h_lim2 : Tendsto (fun t => f_1 y₀ x * (- slope (f_1 s) x t)) (𝓝[<] x)
      (𝓝 (f_1 y₀ x * (-f_12 s x))) :=
    tendsto_const_nhds.mul
      ((hf1_deriv x hx s hs).tendsto_slope.mono_left
        (nhdsWithin_mono x fun _ h => ne_of_lt h)).neg
  exact le_of_tendsto_of_tendsto h_lim1 h_lim2 h_ev

private lemma lspm_crossing_integral_ge {f_12 : ℝ → ℝ → ℝ} (μ : Measure ℝ)
    {lo hi x y₀ s : ℝ} {M₀ : Set ℝ} {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hM₀ : μ M₀ ≠ ⊤)
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_12 u t)
    (hf12_lspm : LogSupermodularOn f_12 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hx : x ∈ Set.Ioo lo hi) (hy₀ : y₀ ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi)
    (hy₀s : y₀ ≤ s)
    (hc_eq : c * f_12 y₀ x ≤ ∫ t in Set.Ioo lo hi, f_12 y₀ t * crossingKernel μ M₀ x t ∂volume) :
    c * f_12 s x ≤ ∫ t in Set.Ioo lo hi, f_12 s t * crossingKernel μ M₀ x t ∂volume := by
  set I := Set.Ioo lo hi
  let K : I → I → ℝ := fun a b => f_12 a.1 b.1
  have hK : LogSupermodular K :=
    ⟨fun a b => (hf12_pos a.1 a.2 b.1 b.2).le,
      fun a₁ a₂ b₁ b₂ ha hb => hf12_lspm.2 a₁.2 a₂.2 ha b₁.2 b₂.2 hb⟩
  have hK_pos : ∀ a b : I, 0 < K a b := fun a b => hf12_pos a.1 a.2 b.1 b.2
  set xI : I := ⟨x, hx⟩
  let h_sub : I → ℝ := fun t => Function.update (crossingKernel μ M₀ x) x (-1) t.1
  have hh_sub : SingleCrossingUp h_sub := by
    refine ⟨xI, fun t ht => ?_, fun t ht => ?_⟩
    · dsimp [h_sub]
      rcases eq_or_lt_of_le ht with rfl | htx
      · dsimp [xI]; rw [Function.update_self]; norm_num
      · have htx' : t.1 < x := htx
        have hne : t.1 ≠ x := ne_of_lt htx'
        rw [Function.update_of_ne hne]
        unfold crossingKernel Measure.real
        have h1 : ¬ x < t.1 := not_lt.2 htx'.le
        simp only [h1, ↓reduceIte, htx']
        exact neg_nonpos.2 ENNReal.toReal_nonneg
    · dsimp [h_sub]
      have hxt : x < t.1 := ht
      rw [Function.update_of_ne hxt.ne']
      unfold crossingKernel Measure.real
      simp only [hxt, ↓reduceIte]
      exact ENNReal.toReal_nonneg
  set ν₀ : Measure I := (volume.restrict I).comap Subtype.val
  set ν : Measure I := ν₀ + ENNReal.ofReal c • Measure.dirac xI
  have hν₀_fin : ν₀ Set.univ < ⊤ := by
    dsimp [ν₀]
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.2 hs) _
      MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype]
    change (volume.restrict I) {x | x ∈ I} < ⊤
    have h_set : {x | x ∈ I} = I := rfl
    rw [h_set, Measure.restrict_apply measurableSet_Ioo, Set.inter_self]
    exact volume_Ioo_lt_top
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by
      dsimp [ν]
      have hd : (Measure.dirac xI) Set.univ = 1 := measure_univ
      rw [hd, mul_one]
      exact ENNReal.add_lt_top.2 ⟨hν₀_fin, ENNReal.ofReal_lt_top⟩⟩
  have h_upd_eq : ∀ u ∈ I,
      ∫ t in I, f_12 u t * Function.update (crossingKernel μ M₀ x) x (-1) t ∂volume =
        ∫ t in I, f_12 u t * crossingKernel μ M₀ x t ∂volume := by
    intro u _
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have h_null : ({x} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton x
    filter_upwards [h_null] with t ht _
    rw [Function.update_of_ne ht]
  have h_comap_eq : ∀ (u) (hu : u ∈ I),
      ∫ t : I, K ⟨u, hu⟩ t * h_sub t ∂ν₀ =
        ∫ t in I, f_12 u t * crossingKernel μ M₀ x t ∂volume := by
    intro u hu
    dsimp only [K, h_sub, ν₀]
    rw [integral_subtype_comap measurableSet_Ioo
      (fun t => f_12 u t * Function.update (crossingKernel μ M₀ x) x (-1) t),
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]
    exact h_upd_eq u hu
  have h_dirac_eq : ∀ (u) (hu : u ∈ I),
      ∫ t : I, K ⟨u, hu⟩ t * h_sub t ∂(ENNReal.ofReal c • Measure.dirac xI) = - (c * f_12 u x) := by
    intro u hu
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc_nonneg]
    dsimp [K, h_sub, xI]
    rw [Function.update_self]
    ring
  have h_int_ν : ∀ a : I, Integrable (fun t : I => K a t * h_sub t) ν := by
    intro a
    have hf12_a_cont : Continuous (fun t : I => f_12 a.1 t.1) :=
      continuousOn_iff_continuous_domRestrict.1
        ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self a.2)).mono
          Set.Ioo_subset_Icc_self)
    have hh_meas : Measurable h_sub := by
      have h_eq : h_sub = fun t : I => if t.1 = x then (-1 : ℝ) else crossingKernel μ M₀ x t.1 := by
        ext t; simp [h_sub, Function.update_apply]
      rw [h_eq]
      exact Measurable.ite ((measurableSet_singleton x).preimage measurable_subtype_coe)
        measurable_const ((measurable_crossingKernel μ M₀ x hM₀).comp measurable_subtype_coe)
    have h_meas : AEStronglyMeasurable (fun t : I => K a t * h_sub t) ν :=
      (hf12_a_cont.measurable.mul hh_meas).aestronglyMeasurable
    obtain ⟨C₁₂, hC₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self a.2))
    set B : ℝ := max C₁₂ 0 * (max (μ.real M₀) 1)
    have h_bdd : ∀ t : I, ‖K a t * h_sub t‖ ≤ B := by
      intro t
      have hbd1 : ‖K a t‖ ≤ max C₁₂ 0 :=
        (hC₁₂ t.1 (Set.Ioo_subset_Icc_self t.2)).trans (le_max_left _ _)
      have hbd2 : ‖h_sub t‖ ≤ max (μ.real M₀) 1 := by
        dsimp [h_sub]
        by_cases htx : t.1 = x
        · rw [htx, Function.update_self, abs_neg, abs_one]; exact le_max_right _ _
        · rw [Function.update_of_ne htx]
          unfold crossingKernel
          by_cases h1 : x < t.1
          · simp only [h1, ↓reduceIte]
            rw [abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
          · have h2 : t.1 < x := lt_of_le_of_ne (not_lt.1 h1) htx
            simp only [h1, ↓reduceIte, h2]
            rw [abs_neg, abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul hbd1 hbd2 (norm_nonneg _) (le_max_right _ _)
    exact ⟨h_meas, @HasFiniteIntegral.of_bounded _ _ _ _ _ hν_fin _ B (Eventually.of_forall h_bdd)⟩
  have h_sum_eq : ∀ (u) (hu : u ∈ I),
      ∫ t : I, K ⟨u, hu⟩ t * h_sub t ∂ν =
        (∫ t in I, f_12 u t * crossingKernel μ M₀ x t ∂volume) - c * f_12 u x := by
    intro u hu
    have ha_int_0 : Integrable (fun t : I => K ⟨u, hu⟩ t * h_sub t) ν₀ :=
      (h_int_ν ⟨u, hu⟩).mono_measure (Measure.le_add_right le_rfl)
    have ha_int_d : Integrable (fun t : I => K ⟨u, hu⟩ t * h_sub t)
        (ENNReal.ofReal c • Measure.dirac xI) :=
      (h_int_ν ⟨u, hu⟩).mono_measure (Measure.le_add_left le_rfl)
    rw [integral_add_measure ha_int_0 ha_int_d, h_comap_eq u hu, h_dirac_eq u hu]
    ring
  have h1 : 0 ≤ ∫ t : I, K ⟨y₀, hy₀⟩ t * h_sub t ∂ν := by
    rw [h_sum_eq y₀ hy₀]; linarith
  have h2 := lspm_single_crossing_integral ν hK hK_pos hh_sub h_int_ν (x₁ := ⟨y₀, hy₀⟩)
    (x₂ := ⟨s, hs⟩) hy₀s h1
  rw [h_sum_eq s hs] at h2
  linarith

private lemma term1_nonpos_of_lspm {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ}
    (μ : Measure ℝ) {W : ℝ → ℝ} {lo hi x y₀ s : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_12 u t)
    (hf1_lspm : LogSupermodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lspm : LogSupermodularOn f_12 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hx : x ∈ Set.Ioo lo hi) (hy₀ : y₀ ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi)
    (hy₀s : y₀ ≤ s)
    (hstat : f_1 y₀ x ≤ bellmanDerivExpr p f f_1 μ W lo hi y₀) :
    p.r * f_1 s x ≤
      p.kappa * ∫ z in matchingSection (matchingSet f W) y₀ ∩ Set.Icc lo hi,
        (f_1 s z - f_1 s x) ∂μ := by
  set D := Set.Icc lo hi
  set My₀ := matchingSection (matchingSet f W) y₀ ∩ D
  have hMy₀_meas : MeasurableSet My₀ :=
    measurableSet_matchingSection_inter f W
      (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hy₀)) hW_cont
  have hMy₀_fin : μ My₀ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  have hden_pos : 0 < p.r + p.kappa * μ.real My₀ := bellmanDerivExpr_denom_pos p μ My₀
  have hstat' : p.r * f_1 y₀ x ≤ p.kappa * ∫ z in My₀, (f_1 y₀ z - f_1 y₀ x) ∂μ := by
    unfold bellmanDerivExpr at hstat
    rw [le_div_iff₀ hden_pos] at hstat
    have hf1_int : IntegrableOn (fun z => f_1 y₀ z) My₀ μ :=
      (continuousOn_Icc_integrableOn
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hy₀))).mono_set
        Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ : ℝ => f_1 y₀ x) My₀ μ :=
      integrableOn_const hMy₀_fin (by simp)
    rw [integral_sub hf1_int hc_int, setIntegral_const, smul_eq_mul]
    linarith
  have hfub_y₀ := fubini_f1_diff_eq μ hMy₀_meas Set.inter_subset_right hf1_cont hf12_cont
    hf1_deriv hx hy₀
  have hfub_s := fubini_f1_diff_eq μ hMy₀_meas Set.inter_subset_right hf1_cont hf12_cont
    hf1_deriv hx hs
  set c : ℝ := (p.r / p.kappa) * (f_1 y₀ x / f_12 y₀ x)
  have hf12_y₀x_pos : 0 < f_12 y₀ x := hf12_pos y₀ hy₀ x hx
  have hc_nonneg : 0 ≤ c :=
    mul_nonneg (div_nonneg p.hr.le p.kappa_pos.le)
      (div_nonneg (hf1_pos y₀ hy₀ x hx).le hf12_y₀x_pos.le)
  have hc_eq : c * f_12 y₀ x ≤ ∫ t in Set.Ioo lo hi, f_12 y₀ t * crossingKernel μ My₀ x t ∂volume := by
    have hmul : c * f_12 y₀ x = (p.r / p.kappa) * f_1 y₀ x := by
      dsimp [c]; field_simp [hf12_y₀x_pos.ne']
    rw [hmul, ← hfub_y₀, div_mul_eq_mul_div, div_le_iff₀ p.kappa_pos]
    linarith
  have hcross := lspm_crossing_integral_ge μ hc_nonneg hMy₀_fin hf12_cont hf12_pos hf12_lspm
    hx hy₀ hs hy₀s hc_eq
  rw [← hfub_s] at hcross
  have hrat := lspm_cross_deriv_ratio hf1_lspm hf1_deriv hy₀ hs hx hy₀s
  have h_key : (p.r / p.kappa) * f_1 s x ≤ c * f_12 s x := by
    dsimp [c]
    have hdiv : f_1 s x ≤ (f_1 y₀ x / f_12 y₀ x) * f_12 s x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hf12_y₀x_pos]
      exact hrat
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiv (div_nonneg p.hr.le p.kappa_pos.le)
  have h3 := h_key.trans hcross
  rw [div_mul_eq_mul_div, div_le_iff₀ p.kappa_pos] at h3
  linarith

private lemma lsub_crossing_integral_ge {f_12 : ℝ → ℝ → ℝ} (μ : Measure ℝ)
    {lo hi x y₀ s : ℝ} {M₀ : Set ℝ} {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hM₀ : μ M₀ ≠ ⊤)
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_neg : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, f_12 u t < 0)
    (hf12_lsub : LogSubmodularOn (fun u t => - f_12 u t) (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hx : x ∈ Set.Ioo lo hi) (hy₀ : y₀ ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi)
    (hy₀s : y₀ ≤ s)
    (hc_eq : c * (-f_12 y₀ x) ≤
      ∫ t in Set.Ioo lo hi, (-f_12 y₀ t) * (-crossingKernel μ M₀ x t) ∂volume) :
    c * (-f_12 s x) ≤
      ∫ t in Set.Ioo lo hi, (-f_12 s t) * (-crossingKernel μ M₀ x t) ∂volume := by
  set I := Set.Ioo lo hi
  let K : I → Iᵒᵈ → ℝ := fun a b => - f_12 a.1 (OrderDual.ofDual b).1
  have hK : LogSupermodular K :=
    ⟨fun a b => neg_nonneg.2 (hf12_neg a.1 a.2 (OrderDual.ofDual b).1 (OrderDual.ofDual b).2).le,
      fun a₁ a₂ b₁ b₂ ha hb => by
        have h_lsub := hf12_lsub.2 a₁.2 a₂.2 ha (OrderDual.ofDual b₂).2 (OrderDual.ofDual b₁).2 hb
        simpa [K] using h_lsub⟩
  have hK_pos : ∀ a : I, ∀ b : Iᵒᵈ, 0 < K a b := fun a b =>
    neg_pos.2 (hf12_neg a.1 a.2 (OrderDual.ofDual b).1 (OrderDual.ofDual b).2)
  set xI : I := ⟨x, hx⟩
  let h_sub : Iᵒᵈ → ℝ := fun t =>
    Function.update (fun u => -crossingKernel μ M₀ x u) x (-1) (OrderDual.ofDual t).1
  have hh_sub : SingleCrossingUp h_sub := by
    refine ⟨OrderDual.toDual xI, fun t ht => ?_, fun t ht => ?_⟩
    · dsimp [h_sub]
      have hxt : x ≤ (OrderDual.ofDual t).1 := ht
      rcases eq_or_lt_of_le hxt with h_eq | hlt
      · rw [← h_eq, Function.update_self]; norm_num
      · rw [Function.update_of_ne hlt.ne']
        unfold crossingKernel Measure.real
        simp only [hlt, ↓reduceIte, neg_nonpos]
        exact ENNReal.toReal_nonneg
    · dsimp [h_sub]
      have htx : (OrderDual.ofDual t).1 < x := ht
      rw [Function.update_of_ne htx.ne]
      unfold crossingKernel Measure.real
      have h1 : ¬ x < (OrderDual.ofDual t).1 := not_lt.2 htx.le
      simp only [h1, ↓reduceIte, htx, neg_neg]
      exact ENNReal.toReal_nonneg
  set ν₀I : Measure I := (volume.restrict I).comap Subtype.val
  let e : I ≃ᵐ Iᵒᵈ :=
    { toFun := OrderDual.toDual
      invFun := OrderDual.ofDual
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_id
      measurable_invFun := measurable_id }
  set ν₀ : Measure Iᵒᵈ := ν₀I.map e
  set ν : Measure Iᵒᵈ := ν₀ + ENNReal.ofReal c • Measure.dirac (OrderDual.toDual xI)
  have hν₀I_fin : ν₀I Set.univ < ⊤ := by
    dsimp [ν₀I]
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.2 hs) _
      MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype]
    change (volume.restrict I) {x | x ∈ I} < ⊤
    have h_set : {x | x ∈ I} = I := rfl
    rw [h_set, Measure.restrict_apply measurableSet_Ioo, Set.inter_self]
    exact volume_Ioo_lt_top
  have hν₀_fin : ν₀ Set.univ < ⊤ := by
    rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hν₀I_fin
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by
      dsimp [ν]
      have hd : (Measure.dirac (OrderDual.toDual xI)) Set.univ = 1 := measure_univ
      rw [hd, mul_one]
      exact ENNReal.add_lt_top.2 ⟨hν₀_fin, ENNReal.ofReal_lt_top⟩⟩
  have h_upd_eq : ∀ u ∈ I,
      ∫ t in I, (-f_12 u t) * Function.update (fun v => -crossingKernel μ M₀ x v) x (-1) t ∂volume =
        ∫ t in I, (-f_12 u t) * (-crossingKernel μ M₀ x t) ∂volume := by
    intro u _
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have h_null : ({x} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton x
    filter_upwards [h_null] with t ht _
    rw [Function.update_of_ne ht]
  have h_map_eq : ∀ (u) (hu : u ∈ I),
      ∫ t : Iᵒᵈ, K ⟨u, hu⟩ t * h_sub t ∂ν₀ =
        ∫ t in I, (-f_12 u t) * (-crossingKernel μ M₀ x t) ∂volume := by
    intro u hu
    have h_meas_fn : AEStronglyMeasurable (fun t : Iᵒᵈ => K ⟨u, hu⟩ t * h_sub t) ν₀ := by
      have hf12_u_cont : Continuous (fun t : Iᵒᵈ => -f_12 u (OrderDual.ofDual t).1) :=
        continuousOn_iff_continuous_domRestrict.1
          ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hu)).neg.mono
            Set.Ioo_subset_Icc_self)
      have hh_meas : Measurable h_sub := by
        have h_eq : h_sub = fun t : Iᵒᵈ =>
            if (OrderDual.ofDual t).1 = x then (-1 : ℝ)
            else -crossingKernel μ M₀ x (OrderDual.ofDual t).1 := by
          ext t; simp [h_sub, Function.update_apply]
        rw [h_eq]
        have h_of : Measurable (fun t : Iᵒᵈ => (OrderDual.ofDual t).1) :=
          measurable_subtype_coe.comp e.symm.measurable
        exact Measurable.ite ((measurableSet_singleton x).preimage h_of)
          measurable_const ((measurable_crossingKernel μ M₀ x hM₀).neg.comp h_of)
      exact (hf12_u_cont.measurable.mul hh_meas).aestronglyMeasurable
    rw [MeasureTheory.integral_map e.measurable.aemeasurable h_meas_fn]
    have h_eq_integrand : (fun x_1 : I => K ⟨u, hu⟩ (e x_1) * h_sub (e x_1)) =
        fun x_1 : I => (-f_12 u x_1.1) * Function.update (fun v => -crossingKernel μ M₀ x v) x (-1) x_1.1 := rfl
    rw [h_eq_integrand]
    dsimp only [ν₀I]
    rw [integral_subtype_comap measurableSet_Ioo
      (fun t => (-f_12 u t) * Function.update (fun v => -crossingKernel μ M₀ x v) x (-1) t),
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_self]
    exact h_upd_eq u hu
  have h_dirac_eq : ∀ (u) (hu : u ∈ I),
      ∫ t : Iᵒᵈ, K ⟨u, hu⟩ t * h_sub t ∂(ENNReal.ofReal c • Measure.dirac (OrderDual.toDual xI)) =
        - (c * (-f_12 u x)) := by
    intro u hu
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc_nonneg]
    dsimp [K, h_sub, xI]
    rw [Function.update_self]
    ring
  have h_int_ν : ∀ a : I, Integrable (fun t : Iᵒᵈ => K a t * h_sub t) ν := by
    intro a
    have hf12_a_cont : Continuous (fun t : Iᵒᵈ => -f_12 a.1 (OrderDual.ofDual t).1) :=
      continuousOn_iff_continuous_domRestrict.1
        ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self a.2)).neg.mono
          Set.Ioo_subset_Icc_self)
    have hh_meas : Measurable h_sub := by
      have h_eq : h_sub = fun t : Iᵒᵈ =>
          if (OrderDual.ofDual t).1 = x then (-1 : ℝ)
          else -crossingKernel μ M₀ x (OrderDual.ofDual t).1 := by
        ext t; simp [h_sub, Function.update_apply]
      rw [h_eq]
      have h_of : Measurable (fun t : Iᵒᵈ => (OrderDual.ofDual t).1) :=
        measurable_subtype_coe.comp e.symm.measurable
      exact Measurable.ite ((measurableSet_singleton x).preimage h_of)
        measurable_const ((measurable_crossingKernel μ M₀ x hM₀).neg.comp h_of)
    have h_meas : AEStronglyMeasurable (fun t : Iᵒᵈ => K a t * h_sub t) ν :=
      (hf12_a_cont.measurable.mul hh_meas).aestronglyMeasurable
    obtain ⟨C₁₂, hC₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self a.2))
    set B : ℝ := max C₁₂ 0 * (max (μ.real M₀) 1)
    have h_bdd : ∀ t : Iᵒᵈ, ‖K a t * h_sub t‖ ≤ B := by
      intro t
      have hbd1 : ‖K a t‖ ≤ max C₁₂ 0 := by
        dsimp [K]
        rw [abs_neg]
        exact (hC₁₂ (OrderDual.ofDual t).1
          (Set.Ioo_subset_Icc_self (OrderDual.ofDual t).2)).trans (le_max_left C₁₂ 0)
      have hbd2 : ‖h_sub t‖ ≤ max (μ.real M₀) 1 := by
        dsimp [h_sub]
        by_cases htx : (OrderDual.ofDual t).1 = x
        · rw [htx, Function.update_self, abs_neg, abs_one]; exact le_max_right _ _
        · rw [Function.update_of_ne htx]
          unfold crossingKernel
          by_cases h1 : x < (OrderDual.ofDual t).1
          · simp only [h1, ↓reduceIte]
            rw [abs_neg, abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
          · have h2 : (OrderDual.ofDual t).1 < x := lt_of_le_of_ne (not_lt.1 h1) htx
            simp only [h1, ↓reduceIte, h2]
            rw [neg_neg, abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul hbd1 hbd2 (norm_nonneg _) (le_max_right _ _)
    exact ⟨h_meas, @HasFiniteIntegral.of_bounded _ _ _ _ _ hν_fin _ B (Eventually.of_forall h_bdd)⟩
  have h_sum_eq : ∀ (u) (hu : u ∈ I),
      ∫ t : Iᵒᵈ, K ⟨u, hu⟩ t * h_sub t ∂ν =
        (∫ t in I, (-f_12 u t) * (-crossingKernel μ M₀ x t) ∂volume) - c * (-f_12 u x) := by
    intro u hu
    have ha_int_0 : Integrable (fun t : Iᵒᵈ => K ⟨u, hu⟩ t * h_sub t) ν₀ :=
      (h_int_ν ⟨u, hu⟩).mono_measure (Measure.le_add_right le_rfl)
    have ha_int_d : Integrable (fun t : Iᵒᵈ => K ⟨u, hu⟩ t * h_sub t)
        (ENNReal.ofReal c • Measure.dirac (OrderDual.toDual xI)) :=
      (h_int_ν ⟨u, hu⟩).mono_measure (Measure.le_add_left le_rfl)
    rw [integral_add_measure ha_int_0 ha_int_d, h_map_eq u hu, h_dirac_eq u hu]
    ring
  have h1 : 0 ≤ ∫ t : Iᵒᵈ, K ⟨y₀, hy₀⟩ t * h_sub t ∂ν := by
    rw [h_sum_eq y₀ hy₀]; linarith
  have h2 := lspm_single_crossing_integral ν hK hK_pos hh_sub h_int_ν (x₁ := ⟨y₀, hy₀⟩)
    (x₂ := ⟨s, hs⟩) hy₀s h1
  rw [h_sum_eq s hs] at h2
  linarith

private lemma term1_nonpos_of_lsub {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ}
    (μ : Measure ℝ) {W : ℝ → ℝ} {lo hi x y₀ s : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_neg : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, f_12 u t < 0)
    (hf1_lsub : LogSubmodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lsub : LogSubmodularOn (fun u t => - f_12 u t) (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hx : x ∈ Set.Ioo lo hi) (hy₀ : y₀ ∈ Set.Ioo lo hi) (hs : s ∈ Set.Ioo lo hi)
    (hy₀s : y₀ ≤ s)
    (hstat : f_1 y₀ x ≤ bellmanDerivExpr p f f_1 μ W lo hi y₀) :
    p.r * f_1 s x ≤
      p.kappa * ∫ z in matchingSection (matchingSet f W) y₀ ∩ Set.Icc lo hi,
        (f_1 s z - f_1 s x) ∂μ := by
  set D := Set.Icc lo hi
  set My₀ := matchingSection (matchingSet f W) y₀ ∩ D
  have hMy₀_meas : MeasurableSet My₀ :=
    measurableSet_matchingSection_inter f W
      (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hy₀)) hW_cont
  have hMy₀_fin : μ My₀ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  have hden_pos : 0 < p.r + p.kappa * μ.real My₀ := bellmanDerivExpr_denom_pos p μ My₀
  have hstat' : p.r * f_1 y₀ x ≤ p.kappa * ∫ z in My₀, (f_1 y₀ z - f_1 y₀ x) ∂μ := by
    unfold bellmanDerivExpr at hstat
    rw [le_div_iff₀ hden_pos] at hstat
    have hf1_int : IntegrableOn (fun z => f_1 y₀ z) My₀ μ :=
      (continuousOn_Icc_integrableOn
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hy₀))).mono_set
        Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ : ℝ => f_1 y₀ x) My₀ μ :=
      integrableOn_const hMy₀_fin (by simp)
    rw [integral_sub hf1_int hc_int, setIntegral_const, smul_eq_mul]
    linarith
  have hfub_y₀ := fubini_f1_diff_eq μ hMy₀_meas Set.inter_subset_right hf1_cont hf12_cont
    hf1_deriv hx hy₀
  have hfub_s := fubini_f1_diff_eq μ hMy₀_meas Set.inter_subset_right hf1_cont hf12_cont
    hf1_deriv hx hs
  have hflip : ∀ u, (fun t => f_12 u t * crossingKernel μ My₀ x t) =
      fun t => (- f_12 u t) * (- crossingKernel μ My₀ x t) := fun u => by ext t; ring
  set c : ℝ := (p.r / p.kappa) * (f_1 y₀ x / (- f_12 y₀ x))
  have hf12_y₀x_pos : 0 < - f_12 y₀ x := neg_pos.2 (hf12_neg y₀ hy₀ x hx)
  have hc_nonneg : 0 ≤ c :=
    mul_nonneg (div_nonneg p.hr.le p.kappa_pos.le)
      (div_nonneg (hf1_pos y₀ hy₀ x hx).le hf12_y₀x_pos.le)
  have hc_eq : c * (-f_12 y₀ x) ≤
      ∫ t in Set.Ioo lo hi, (-f_12 y₀ t) * (-crossingKernel μ My₀ x t) ∂volume := by
    have hmul : c * (-f_12 y₀ x) = (p.r / p.kappa) * f_1 y₀ x := by
      dsimp [c]; field_simp [p.kappa_pos.ne', (hf12_neg y₀ hy₀ x hx).ne]
    rw [hmul, ← hflip y₀, ← hfub_y₀, div_mul_eq_mul_div, div_le_iff₀ p.kappa_pos]
    linarith
  have hcross := lsub_crossing_integral_ge μ hc_nonneg hMy₀_fin hf12_cont hf12_neg hf12_lsub
    hx hy₀ hs hy₀s hc_eq
  rw [← hflip s, ← hfub_s] at hcross
  have hrat := lsub_cross_deriv_ratio hf1_lsub hf1_deriv hy₀ hs hx hy₀s
  have h_key : (p.r / p.kappa) * f_1 s x ≤ c * (-f_12 s x) := by
    dsimp [c]
    have hdiv : f_1 s x ≤ (f_1 y₀ x / (- f_12 y₀ x)) * (- f_12 s x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hf12_y₀x_pos]
      linarith [hrat]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiv (div_nonneg p.hr.le p.kappa_pos.le)
  have h3 := h_key.trans hcross
  rw [div_mul_eq_mul_div, div_le_iff₀ p.kappa_pos] at h3
  linarith

/-! ## Theorem 1: Quasiconcavity of Net Surplus & Convexity of Matching Sections -/

private lemma quasiconcave_of_Ioo {lo hi : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc lo hi))
    (hg_Ioo : ∀ y₁ ∈ Set.Ioo lo hi, ∀ y₂ ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc y₁ y₂,
      min (g y₁) (g y₂) ≤ g y) :
    ∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc y₁ y₂,
      min (g y₁) (g y₂) ≤ g y := by
  intro y₁ hy₁ y₂ hy₂ z hz
  rcases eq_or_lt_of_le (hz.1.trans hz.2) with hy₁₂ | _
  · have : z = y₁ := le_antisymm (hz.2.trans hy₁₂.symm.le) hz.1
    rw [this, hy₁₂]; exact min_le_left _ _
  · rcases eq_or_lt_of_le hz.1 with hy₁z | hy₁_lt
    · rw [← hy₁z]; exact min_le_left _ _
    · rcases eq_or_lt_of_le hz.2 with hy₂z | h_lt₂
      · rw [hy₂z]; exact min_le_right _ _
      · have hz_Ioo : z ∈ Set.Ioo lo hi :=
          ⟨lt_of_le_of_lt hy₁.1 hy₁_lt, lt_of_lt_of_le h_lt₂ hy₂.2⟩
        have h_den : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h1_tend : Tendsto (fun n : ℕ => y₁ + (z - y₁) / ((n : ℝ) + 2)) atTop (𝓝 y₁) := by
          simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := z - y₁)).div_atTop h_den)
        have h2_tend : Tendsto (fun n : ℕ => y₂ - (y₂ - z) / ((n : ℝ) + 2)) atTop (𝓝 y₂) := by
          simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y₂ - z)).div_atTop h_den)
        have h_min_lim : Tendsto
            (fun n : ℕ => min (g (y₁ + (z - y₁) / ((n : ℝ) + 2)))
              (g (y₂ - (y₂ - z) / ((n : ℝ) + 2))))
            atTop (𝓝 (min (g y₁) (g y₂))) := by
          have hmem1 : ∀ n : ℕ, y₁ + (z - y₁) / ((n : ℝ) + 2) ∈ Set.Icc lo hi := fun n => by
            have hn : (0 : ℝ) < n + 2 := by positivity
            have hd1 : 0 < (z - y₁) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hy₁_lt) hn
            have hd2 : (z - y₁) / ((n : ℝ) + 2) ≤ z - y₁ :=
              div_le_self (sub_pos.2 hy₁_lt).le (by linarith)
            exact ⟨by linarith [hy₁.1], by linarith [hz_Ioo.2]⟩
          have hmem2 : ∀ n : ℕ, y₂ - (y₂ - z) / ((n : ℝ) + 2) ∈ Set.Icc lo hi := fun n => by
            have hn : (0 : ℝ) < n + 2 := by positivity
            have hd1 : 0 < (y₂ - z) / ((n : ℝ) + 2) := div_pos (sub_pos.2 h_lt₂) hn
            have hd2 : (y₂ - z) / ((n : ℝ) + 2) ≤ y₂ - z :=
              div_le_self (sub_pos.2 h_lt₂).le (by linarith)
            exact ⟨by linarith [hz_Ioo.1], by linarith [hy₂.2]⟩
          have hg1 : Tendsto (fun n : ℕ => g (y₁ + (z - y₁) / ((n : ℝ) + 2))) atTop (𝓝 (g y₁)) :=
            (hg_cont y₁ hy₁).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_tend
                (Eventually.of_forall hmem1))
          have hg2 : Tendsto (fun n : ℕ => g (y₂ - (y₂ - z) / ((n : ℝ) + 2))) atTop (𝓝 (g y₂)) :=
            (hg_cont y₂ hy₂).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2_tend
                (Eventually.of_forall hmem2))
          exact hg1.min hg2
        have h_ev : ∀ n : ℕ,
            min (g (y₁ + (z - y₁) / ((n : ℝ) + 2))) (g (y₂ - (y₂ - z) / ((n : ℝ) + 2))) ≤ g z := by
          intro n
          have hn : (0 : ℝ) < n + 2 := by positivity
          have hd1 : 0 < (z - y₁) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hy₁_lt) hn
          have hd1' : (z - y₁) / ((n : ℝ) + 2) ≤ z - y₁ :=
            div_le_self (sub_pos.2 hy₁_lt).le (by linarith)
          have hd2 : 0 < (y₂ - z) / ((n : ℝ) + 2) := div_pos (sub_pos.2 h_lt₂) hn
          have hd2' : (y₂ - z) / ((n : ℝ) + 2) ≤ y₂ - z :=
            div_le_self (sub_pos.2 h_lt₂).le (by linarith)
          exact hg_Ioo _ ⟨by linarith [hy₁.1], by linarith [hz_Ioo.2]⟩
            _ ⟨by linarith [hz_Ioo.1], by linarith [hy₂.2]⟩
            z ⟨by linarith, by linarith⟩
        exact le_of_tendsto h_min_lim (Eventually.of_forall h_ev)

private lemma surplus_quasiconcave_Icc_of_Ioo {f : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    (hlo : lo ≤ hi)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hIoo_x : lo < hi → ∀ x ∈ Set.Ioo lo hi, ∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi,
      ∀ y ∈ Set.Icc y₁ y₂, min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y) :
    ∀ x ∈ Set.Icc lo hi, ∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc y₁ y₂,
      min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y := by
  intro x hx y₁ hy₁ y₂ hy₂ y hy
  rcases eq_or_lt_of_le hlo with h_eq | hlo_lt
  · have hy_eq : y = y₁ := by linarith [hy.1, hy₁.1, hy.2, hy₁.2, hy₂.1, hy₂.2, h_eq]
    rw [hy_eq]; exact min_le_left _ _
  · rcases eq_or_lt_of_le hx.1 with hx_lo | h_lo_x
    · have h_den : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hx_tend : Tendsto (fun n : ℕ => lo + (hi - lo) / ((n : ℝ) + 2)) atTop (𝓝 lo) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := hi - lo)).div_atTop h_den)
      have hx_mem : ∀ n : ℕ, lo + (hi - lo) / ((n : ℝ) + 2) ∈ Set.Ioo lo hi := fun n => by
        have hn : (0 : ℝ) < n + 2 := by positivity
        have hd1 : 0 < (hi - lo) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hlo_lt) hn
        have hd2 : (hi - lo) / ((n : ℝ) + 2) < hi - lo :=
          div_lt_self (sub_pos.2 hlo_lt) (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hS_cont_x : ∀ z ∈ Set.Icc lo hi, ContinuousOn (fun t => surplus f W t z) (Set.Icc lo hi) :=
        fun z hz => ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ ht => ⟨ht, hz⟩).sub hW_cont).sub (continuousOn_const (c := W z))
      have h_lim_lhs : Tendsto
          (fun n : ℕ => min (surplus f W (lo + (hi - lo) / ((n : ℝ) + 2)) y₁)
            (surplus f W (lo + (hi - lo) / ((n : ℝ) + 2)) y₂))
          atTop (𝓝 (min (surplus f W lo y₁) (surplus f W lo y₂))) := by
        have h1 := (hS_cont_x y₁ hy₁ lo (left_mem_Icc.2 hlo)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
            (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hx_mem n)))
        have h2 := (hS_cont_x y₂ hy₂ lo (left_mem_Icc.2 hlo)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
            (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hx_mem n)))
        exact h1.min h2
      have h_lim_rhs := (hS_cont_x y (Set.Icc_subset_Icc hy₁.1 hy₂.2 hy) lo
        (left_mem_Icc.2 hlo)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
          (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hx_mem n)))
      rw [← hx_lo]
      exact le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs
        (Eventually.of_forall fun n => hIoo_x hlo_lt _ (hx_mem n) y₁ hy₁ y₂ hy₂ y hy)
    · rcases eq_or_lt_of_le hx.2 with hx_hi | h_x_hi
      · have h_den : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hx_tend : Tendsto (fun n : ℕ => hi - (hi - lo) / ((n : ℝ) + 2)) atTop (𝓝 hi) := by
          simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := hi - lo)).div_atTop h_den)
        have hx_mem : ∀ n : ℕ, hi - (hi - lo) / ((n : ℝ) + 2) ∈ Set.Ioo lo hi := fun n => by
          have hn : (0 : ℝ) < n + 2 := by positivity
          have hd1 : 0 < (hi - lo) / ((n : ℝ) + 2) := div_pos (sub_pos.2 hlo_lt) hn
          have hd2 : (hi - lo) / ((n : ℝ) + 2) < hi - lo :=
            div_lt_self (sub_pos.2 hlo_lt) (by linarith)
          exact ⟨by linarith, by linarith⟩
        have hS_cont_x : ∀ z ∈ Set.Icc lo hi, ContinuousOn (fun t => surplus f W t z) (Set.Icc lo hi) :=
          fun z hz => ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ ht => ⟨ht, hz⟩).sub hW_cont).sub (continuousOn_const (c := W z))
        have h_lim_lhs : Tendsto
            (fun n : ℕ => min (surplus f W (hi - (hi - lo) / ((n : ℝ) + 2)) y₁)
              (surplus f W (hi - (hi - lo) / ((n : ℝ) + 2)) y₂))
            atTop (𝓝 (min (surplus f W hi y₁) (surplus f W hi y₂))) := by
          have h1 := (hS_cont_x y₁ hy₁ hi (right_mem_Icc.2 hlo)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
              (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hx_mem n)))
          have h2 := (hS_cont_x y₂ hy₂ hi (right_mem_Icc.2 hlo)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
              (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hx_mem n)))
          exact h1.min h2
        have h_lim_rhs := (hS_cont_x y (Set.Icc_subset_Icc hy₁.1 hy₂.2 hy) hi
          (right_mem_Icc.2 hlo)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tend
            (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hx_mem n)))
        rw [hx_hi]
        exact le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs
          (Eventually.of_forall fun n => hIoo_x hlo_lt _ (hx_mem n) y₁ hy₁ y₂ hy₂ y hy)
      · exact hIoo_x hlo_lt x ⟨h_lo_x, h_x_hi⟩ y₁ hy₁ y₂ hy₂ y hy

private lemma hasDerivAt_surplus_snd {p : SearchParams} {f f_1 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi x y : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_sym : ∀ u ∈ Set.Icc lo hi, ∀ v ∈ Set.Icc lo hi, f u v = f v u)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ z ∈ Set.Icc lo hi, HasDerivAt (fun s => f s z) (f_1 t z) t)
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Ioo lo hi)
    (hzero : μ {z ∈ Set.Icc lo hi | surplus f W y z = 0} = 0) :
    HasDerivAt (fun t => surplus f W x t)
      (f_1 y x - bellmanDerivExpr p f f_1 μ W lo hi y) y := by
  have hfx : HasDerivAt (fun t => f x t) (f_1 y x) y := by
    refine (hf_deriv y hy x hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact hf_sym x hx t (Set.Ioo_subset_Icc_self ht)
  have hW : HasDerivAt W (bellmanDerivExpr p f f_1 μ W lo hi y) y :=
    bellman_hasDerivAt hf_cont hf1_cont hf_deriv hW_cont hBell hy hzero
  have h_eq : (fun t => surplus f W x t) = fun t => (f x t - W x) - W t := by
    ext t; unfold surplus; ring
  rw [h_eq]
  exact (hfx.sub_const (W x)).sub hW

private lemma hasDerivAt_surplus_fst {p : SearchParams} {f f_1 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi u z : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ w ∈ Set.Icc lo hi, HasDerivAt (fun s => f s w) (f_1 t w) t)
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hu : u ∈ Set.Ioo lo hi) (hz : z ∈ Set.Icc lo hi)
    (hzero : μ {w ∈ Set.Icc lo hi | surplus f W u w = 0} = 0) :
    HasDerivAt (fun s => surplus f W s z)
      (f_1 u z - bellmanDerivExpr p f f_1 μ W lo hi u) u := by
  have hfu : HasDerivAt (fun s => f s z) (f_1 u z) u := hf_deriv u hu z hz
  have hW : HasDerivAt W (bellmanDerivExpr p f f_1 μ W lo hi u) u :=
    bellman_hasDerivAt hf_cont hf1_cont hf_deriv hW_cont hBell hu hzero
  have h_eq : (fun s => surplus f W s z) = fun s => (f s z - W s) - W z := rfl
  rw [h_eq]
  exact (hfu.sub hW).sub_const (W z)

private lemma f1_sub_eq_intervalIntegral {f_1 f_12 : ℝ → ℝ → ℝ} {lo hi a b u : ℝ}
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ s ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 s y) (f_12 s t) t)
    (hu : u ∈ Set.Ioo lo hi) (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi) (hab : a ≤ b) :
    f_1 u b - f_1 u a = ∫ t in a..b, f_12 u t := by
  have hsub : Set.Icc a b ⊆ Set.Icc lo hi := Set.Icc_subset_Icc ha.1 hb.2
  have hsub_Ioo : Set.Ioo a b ⊆ Set.Ioo lo hi := fun t ht =>
    ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
  have h1 : ContinuousOn (f_1 u) (Set.Icc a b) :=
    (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hu)).mono hsub
  have h2 : IntervalIntegrable (f_12 u) volume a b :=
    ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hu)).mono
      hsub).intervalIntegrable_of_Icc hab
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h1
    (fun t ht => hf1_deriv t (hsub_Ioo ht) u hu) h2).symm

private lemma continuousOn_sign_Icc_of_Ioo {f_12 : ℝ → ℝ → ℝ} {lo hi u : ℝ}
    (hlo : lo < hi)
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hu : u ∈ Set.Ioo lo hi) :
    ∀ t ∈ Set.Icc lo hi,
      ((∀ w ∈ Set.Ioo lo hi, 0 ≤ f_12 u w) → 0 ≤ f_12 u t) ∧
      ((∀ w ∈ Set.Ioo lo hi, f_12 u w ≤ 0) → f_12 u t ≤ 0) := by
  intro t ht
  have h_ev : ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ Set.Ioo lo hi) ∧ Tendsto seq atTop (𝓝 t) := by
    have h_den : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    rcases eq_or_lt_of_le ht.1 with rfl | ht_lo
    · refine ⟨fun n => min (lo + (hi - lo) / ((n : ℝ) + 2)) ((lo + hi) / 2), fun n => ?_, ?_⟩
      · have hn : (0 : ℝ) < n + 2 := by positivity
        exact ⟨lt_min (by linarith [div_pos (sub_pos.2 hlo) hn]) (by linarith),
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      · have h0 : Tendsto (fun n : ℕ => lo + (hi - lo) / ((n : ℝ) + 2)) atTop (𝓝 lo) := by
          simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := hi - lo)).div_atTop h_den)
        simpa [min_eq_left (by linarith : lo ≤ (lo + hi) / 2)] using
          h0.min (tendsto_const_nhds (x := (lo + hi) / 2))
    · refine ⟨fun n => max (t - (t - lo) / ((n : ℝ) + 2)) ((lo + t) / 2), fun n => ?_, ?_⟩
      · have hn : (0 : ℝ) < n + 2 := by positivity
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith [div_pos (sub_pos.2 ht_lo) hn, ht.2]) (by linarith [ht.2])⟩
      · have h0 : Tendsto (fun n : ℕ => t - (t - lo) / ((n : ℝ) + 2)) atTop (𝓝 t) := by
          simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := t - lo)).div_atTop h_den)
        simpa [max_eq_left (by linarith : (lo + t) / 2 ≤ t)] using
          h0.max (tendsto_const_nhds (x := (lo + t) / 2))
  obtain ⟨seq, hseq_I, hseq_lim⟩ := h_ev
  have h_cont_t : ContinuousOn (f_12 u) (Set.Icc lo hi) :=
    continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hu)
  have h_lim : Tendsto (fun n => f_12 u (seq n)) atTop (𝓝 (f_12 u t)) :=
    (h_cont_t t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hseq_I n)))
  exact ⟨fun hpos => ge_of_tendsto h_lim (Eventually.of_forall fun n => hpos _ (hseq_I n)),
    fun hneg => le_of_tendsto h_lim (Eventually.of_forall fun n => hneg _ (hseq_I n))⟩

/-- **Shimer & Smith (2000), Theorem 1 (Quasiconcavity under Log-Supermodularity)**:
Suppose `f` is symmetric and `C^2`-smooth on `[lo, hi]^2` with `(f, f_1, f_{12})` positive and
log-supermodular on `(lo, hi)^2`. At any symmetric Bellman equilibrium `W` whose zero-surplus
boundaries `{z ∈ [lo, hi] | surplus f W y z = 0}` have `μ`-measure zero on `(lo, hi)`,
the net surplus `y ↦ surplus f W x y` is quasiconcave on `[lo, hi]` for every `x ∈ [lo, hi]`. -/
theorem surplus_quasiconcave_of_logSupermodular {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hlo : lo ≤ hi)
    (hf_sym : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y = f y x)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_12 u t)
    (hf1_lspm : LogSupermodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lspm : LogSupermodularOn f_12 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hzero : ∀ u ∈ Set.Ioo lo hi, μ {z ∈ Set.Icc lo hi | surplus f W u z = 0} = 0) :
    ∀ x ∈ Set.Icc lo hi, ∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc y₁ y₂,
      min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y := by
  set D := Set.Icc lo hi
  set I := Set.Ioo lo hi
  refine surplus_quasiconcave_Icc_of_Ioo hlo hf_cont hW_cont fun hlo_lt x hx => ?_
  have hg_cont : ContinuousOn (fun y => surplus f W x y) D :=
    ((continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx)).sub
      (continuousOn_const (c := W x))).sub hW_cont
  refine quasiconcave_of_Ioo hg_cont fun y₁ hy₁ y₂ hy₂ y hy => ?_
  by_contra! h_bad
  have hy₁₂ : y₁ < y₂ := by
    rcases lt_trichotomy y₁ y₂ with h | rfl | h
    · exact h
    · have : y = y₁ := le_antisymm hy.2 hy.1
      rw [this] at h_bad; exact ((min_le_left _ _).not_gt h_bad).elim
    · exact ((hy.1.trans hy.2).not_gt h).elim
  have hIcc₁₂_Ioo : Set.Icc y₁ y₂ ⊆ I := Set.Icc_subset_Ioo hy₁.1 hy₂.2
  have hIcc₁₂_D : Set.Icc y₁ y₂ ⊆ D := hIcc₁₂_Ioo.trans Set.Ioo_subset_Icc_self
  obtain ⟨y_m, hy_m_mem, hy_m_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨y₁, left_mem_Icc.2 hy₁₂.le⟩ (hg_cont.mono hIcc₁₂_D)
  set m : ℝ := surplus f W x y_m
  set S_min : Set ℝ := Set.Icc y₁ y₂ ∩ (fun u => surplus f W x u) ⁻¹' {m}
  have hS_closed : IsClosed S_min :=
    (hg_cont.mono hIcc₁₂_D).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set y₀ : ℝ := sSup S_min
  have hy₀_mem_S : y₀ ∈ S_min := hS_closed.csSup_mem ⟨y_m, ⟨hy_m_mem, rfl⟩⟩
    ⟨y₂, fun _ h => h.1.2⟩
  have hy₀_mem : y₀ ∈ Set.Icc y₁ y₂ := hy₀_mem_S.1
  have hy₀_val : surplus f W x y₀ = m := hy₀_mem_S.2
  have hm_lt : m < min (surplus f W x y₁) (surplus f W x y₂) := (hy_m_min hy).trans_lt h_bad
  have hy₀_ne₁ : y₀ ≠ y₁ := fun h => by
    rw [← h, hy₀_val] at hm_lt; exact (min_le_left _ _).not_gt hm_lt
  have hy₀_ne₂ : y₀ ≠ y₂ := fun h => by
    rw [← h, hy₀_val] at hm_lt; exact (min_le_right _ _).not_gt hm_lt
  have hy₀_Ioo₁₂ : y₀ ∈ Set.Ioo y₁ y₂ :=
    ⟨lt_of_le_of_ne hy₀_mem.1 hy₀_ne₁.symm, lt_of_le_of_ne hy₀_mem.2 hy₀_ne₂⟩
  have hy₀_Ioo : y₀ ∈ I := ⟨lt_trans hy₁.1 hy₀_Ioo₁₂.1, lt_trans hy₀_Ioo₁₂.2 hy₂.2⟩
  have hy₀_D : y₀ ∈ D := Set.Ioo_subset_Icc_self hy₀_Ioo
  have hm_lt_right : ∀ u ∈ Set.Ioc y₀ y₂, m < surplus f W x u := fun u hu => by
    have hu₁₂ : u ∈ Set.Icc y₁ y₂ := ⟨hy₀_mem.1.trans hu.1.le, hu.2⟩
    refine lt_of_le_of_ne (hy_m_min hu₁₂) fun heq => ?_
    exact hu.1.not_ge (le_csSup ⟨y₂, fun _ h => h.1.2⟩ ⟨hu₁₂, heq.symm⟩)
  set g' : ℝ → ℝ := fun u => f_1 u x - bellmanDerivExpr p f f_1 μ W lo hi u
  have hg'_deriv : ∀ u ∈ I, HasDerivAt (fun t => surplus f W x t) (g' u) u :=
    fun u hu => hasDerivAt_surplus_snd hf_sym hf_cont hf1_cont hf_deriv hW_cont hBell
      (Set.Ioo_subset_Icc_self hx) hu (hzero u hu)
  have hg'_y₀ : g' y₀ = 0 := by
    have hmin : IsLocalMin (fun t => surplus f W x t) y₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hy₀_Ioo₁₂] with t ht
      exact hy₀_val.symm ▸ hy_m_min (Set.Ioo_subset_Icc_self ht)
    exact hmin.hasDerivAt_eq_zero (hg'_deriv y₀ hy₀_Ioo)
  have hf1_x_cont : ContinuousOn (fun u => f_1 u x) I :=
    hf1_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨Set.Ioo_subset_Icc_self hu, Set.Ioo_subset_Icc_self hx⟩)
  have hg'_cont : ContinuousOn g' I :=
    hf1_x_cont.sub (bellmanDerivExpr_continuousOn hf_cont hf1_cont hW_cont hzero)
  have hf12_nonneg_I_D : ∀ u ∈ I, ∀ t ∈ D, 0 ≤ f_12 u t := fun u hu t ht =>
    (continuousOn_sign_Icc_of_Ioo hlo_lt hf12_cont hu t ht).1
      fun w hw => (hf12_pos u hu w hw).le
  set z_cut : ℝ := (lo + x) / 2
  have hz_cut_lo : lo < z_cut := by dsimp [z_cut]; linarith [hx.1]
  have hz_cut_x : z_cut < x := by dsimp [z_cut]; linarith [hx.1]
  have hz_cut_Ioo : z_cut ∈ I := ⟨hz_cut_lo, hz_cut_x.trans hx.2⟩
  have hc₀_pos : 0 < f_1 y₀ x - f_1 y₀ z_cut := by
    have h_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hy₀_Ioo
      (Set.Ioo_subset_Icc_self hz_cut_Ioo) (Set.Ioo_subset_Icc_self hx) hz_cut_x.le
    have h_int_pos : 0 < ∫ t in z_cut..x, f_12 y₀ t := by
      refine intervalIntegral.integral_pos hz_cut_x
        ((continuousOn_uncurry_fst hf12_cont hy₀_D).mono
          (Set.Icc_subset_Icc hz_cut_lo.le hx.2.le))
        (fun t ht => hf12_nonneg_I_D y₀ hy₀_Ioo t ⟨hz_cut_lo.le.trans ht.1.le, ht.2.trans hx.2.le⟩)
        ⟨(z_cut + x) / 2, ⟨by linarith [hz_cut_x], by linarith [hz_cut_x]⟩,
          hf12_pos y₀ hy₀_Ioo _ ⟨by linarith [hz_cut_lo, hz_cut_x], by linarith [hz_cut_x, hx.2]⟩⟩
    linarith
  set c₀ : ℝ := f_1 y₀ x - f_1 y₀ z_cut
  have h_diff_uc : UniformContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x - f_1 q.1 q.2)
      (D ×ˢ Set.Icc lo z_cut) := by
    refine (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
    have h1 : ContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x) (D ×ˢ Set.Icc lo z_cut) :=
      hf1_cont.comp (continuousOn_fst.prodMk continuousOn_const)
        (fun q hq => ⟨hq.1, Set.Ioo_subset_Icc_self hx⟩)
    have h2 : ContinuousOn (fun q : ℝ × ℝ => f_1 q.1 q.2) (D ×ˢ Set.Icc lo z_cut) :=
      hf1_cont.mono (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc le_rfl hz_cut_Ioo.2.le))
    exact h1.sub h2
  obtain ⟨δ₁a, hδ₁a_pos, hδ₁a⟩ := Metric.uniformContinuousOn_iff.1 h_diff_uc (c₀ / 2) (by positivity)
  have hg'_uc : ContinuousWithinAt g' I y₀ := hg'_cont y₀ hy₀_Ioo
  obtain ⟨δ₁b, hδ₁b_pos, hδ₁b⟩ := Metric.tendsto_nhdsWithin_nhds.1 hg'_uc (c₀ / 4) (by positivity)
  set δ₁ : ℝ := min ((y₂ - y₀) / 2) (min (δ₁a / 2) (δ₁b / 2))
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith [hy₀_Ioo₁₂.2])
    (lt_min (half_pos hδ₁a_pos) (half_pos hδ₁b_pos))
  have h_y₀δ₁_hi : y₀ + δ₁ < y₂ := by
    have : δ₁ ≤ (y₂ - y₀) / 2 := min_le_left _ _
    linarith [hy₀_Ioo₁₂.2]
  have h_y₀δ₁_Ioo : Set.Icc y₀ (y₀ + δ₁) ⊆ I := fun u hu =>
    ⟨lt_of_lt_of_le hy₀_Ioo.1 hu.1, lt_of_le_of_lt (hu.2.trans h_y₀δ₁_hi.le) hy₂.2⟩
  set K_rect : Set (ℝ × ℝ) := Set.Icc y₀ (y₀ + δ₁) ×ˢ Set.Icc z_cut x
  have hK_rect_sub : K_rect ⊆ I ×ˢ I := Set.prod_mono h_y₀δ₁_Ioo
    (Set.Icc_subset_Ioo hz_cut_lo hx.2)
  have hK_rect_compact : IsCompact K_rect := isCompact_Icc.prod isCompact_Icc
  have hK_rect_ne : K_rect.Nonempty :=
    ⟨(y₀, x), ⟨left_mem_Icc.2 (by linarith), right_mem_Icc.2 hz_cut_x.le⟩⟩
  have hf12_K_cont : ContinuousOn (Function.uncurry f_12) K_rect :=
    hf12_cont.mono (hK_rect_sub.trans (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK_rect_compact.exists_isMinOn hK_rect_ne hf12_K_cont
  set m₁₂ : ℝ := f_12 p_min.1 p_min.2
  have hm₁₂_pos : 0 < m₁₂ := hf12_pos p_min.1 (hK_rect_sub hp_min_mem).1
    p_min.2 (hK_rect_sub hp_min_mem).2
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.1
    (hK_rect_compact.uniformContinuousOn_of_continuous hf12_K_cont) m₁₂ hm₁₂_pos
  have hsd_lim := tendsto_measureReal_symmDiff_matchingSection hf_cont hW_cont hy₀_D (hzero y₀ hy₀_Ioo)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsd_lim
    (p.r / (4 * p.kappa)) (div_pos p.hr (mul_pos (by norm_num) p.kappa_pos))
  set δ : ℝ := min δ₁ (min (δ₂ / 2) (δ₃ / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (half_pos hδ₂_pos) (half_pos hδ₃_pos))
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_lt₂ : δ < δ₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hδ₂_pos)
  have hδ_lt₃ : δ < δ₃ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self hδ₃_pos)
  have h_not_all_nonpos : ¬ ∀ s ∈ Set.Icc y₀ (y₀ + δ), g' s ≤ 0 := by
    intro h_le0
    have h_ant : surplus f W x (y₀ + δ) ≤ surplus f W x y₀ := by
      have h_sub_Ioo : Set.Icc y₀ (y₀ + δ) ⊆ I :=
        (Set.Icc_subset_Icc_right (by linarith)).trans h_y₀δ₁_Ioo
      have h_deriv_Ioo : DifferentiableOn ℝ (fun t => surplus f W x t)
          (interior (Set.Icc y₀ (y₀ + δ))) := fun t ht =>
        (hg'_deriv t (h_sub_Ioo (interior_subset ht))).differentiableAt.differentiableWithinAt
      have h_le_int : ∀ t ∈ interior (Set.Icc y₀ (y₀ + δ)),
          deriv (fun s => surplus f W x s) t ≤ 0 := fun t ht => by
        rw [(hg'_deriv t (h_sub_Ioo (interior_subset ht))).deriv]
        exact h_le0 t (interior_subset ht)
      have h_diff_le := (convex_Icc y₀ (y₀ + δ)).image_sub_le_mul_sub_of_deriv_le
        (hg_cont.mono (h_sub_Ioo.trans Set.Ioo_subset_Icc_self)) h_deriv_Ioo h_le_int
        y₀ (left_mem_Icc.2 (by linarith)) (y₀ + δ) (right_mem_Icc.2 (by linarith)) (by linarith)
      linarith
    exact (hm_lt_right _ ⟨by linarith, by linarith [h_y₀δ₁_hi, hδ_le₁]⟩).not_ge
      (hy₀_val ▸ h_ant)
  push Not at h_not_all_nonpos
  obtain ⟨s₁, hs₁_mem, hs₁_pos⟩ := h_not_all_nonpos
  have hs₁_sub_Ioo : Set.Icc y₀ s₁ ⊆ I :=
    (Set.Icc_subset_Icc_right hs₁_mem.2).trans
      ((Set.Icc_subset_Icc_right (by linarith)).trans h_y₀δ₁_Ioo)
  obtain ⟨s_star, hs_star_mem, hs_star_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨s₁, right_mem_Icc.2 hs₁_mem.1⟩ (hg'_cont.mono hs₁_sub_Ioo)
  have hs_star_pos : 0 < g' s_star := lt_of_lt_of_le hs₁_pos (hs_star_max (right_mem_Icc.2 hs₁_mem.1))
  set Z : Set ℝ := Set.Icc y₀ s_star ∩ g' ⁻¹' Set.Iic 0
  have hs_star_sub_Ioo : Set.Icc y₀ s_star ⊆ I :=
    (Set.Icc_subset_Icc_right hs_star_mem.2).trans hs₁_sub_Ioo
  have hZ_closed : IsClosed Z :=
    (hg'_cont.mono hs_star_sub_Ioo).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set y₀' : ℝ := sSup Z
  have hy₀'_Z : y₀' ∈ Z := hZ_closed.csSup_mem ⟨y₀, ⟨left_mem_Icc.2 hs_star_mem.1, by simp [hg'_y₀]⟩⟩
    ⟨s_star, fun _ h => h.1.2⟩
  have hy₀'_lt_s_star : y₀' < s_star := lt_of_le_of_ne hy₀'_Z.1.2 fun heq => by
    have h0 : g' y₀' ≤ 0 := hy₀'_Z.2
    rw [heq] at h0; exact hs_star_pos.not_ge h0
  have hg'_y₀' : g' y₀' = 0 := by
    refine le_antisymm hy₀'_Z.2 ?_
    by_contra! hneg
    obtain ⟨u, hu_mem, hu_zero⟩ := intermediate_value_Icc hy₀'_lt_s_star.le
      (hg'_cont.mono ((Set.Icc_subset_Icc_left hy₀'_Z.1.1).trans hs_star_sub_Ioo))
      ⟨hneg.le, hs_star_pos.le⟩
    have hu_le : u ≤ y₀' := le_csSup ⟨s_star, fun _ h => h.1.2⟩
      ⟨⟨hy₀'_Z.1.1.trans hu_mem.1, hu_mem.2⟩, hu_zero.le⟩
    have hu_ne : u ≠ y₀' := fun h => by rw [h] at hu_zero; exact hneg.ne hu_zero
    exact hu_ne (le_antisymm hu_le hu_mem.1)
  have hg'_nonneg_between : ∀ u ∈ Set.Icc y₀' s_star, 0 ≤ g' u := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h_lt
    · exact hg'_y₀'.ge
    · by_contra! hneg
      exact h_lt.not_ge (le_csSup ⟨s_star, fun _ h => h.1.2⟩
        ⟨⟨hy₀'_Z.1.1.trans hu.1, hu.2⟩, hneg.le⟩)
  have hy₀'_Ioo : y₀' ∈ I := hs_star_sub_Ioo hy₀'_Z.1
  have hs_star_Ioo : s_star ∈ I := hs₁_sub_Ioo hs_star_mem
  have hy₀'_δ : y₀' ∈ Set.Icc y₀ (y₀ + δ) :=
    ⟨hy₀'_Z.1.1, hy₀'_Z.1.2.trans (hs_star_mem.2.trans hs₁_mem.2)⟩
  have hs_star_δ : s_star ∈ Set.Icc y₀ (y₀ + δ) :=
    ⟨hs_star_mem.1, hs_star_mem.2.trans hs₁_mem.2⟩
  have hy₀'_s_sub_Ioo : Set.Icc y₀' s_star ⊆ I :=
    (Set.Icc_subset_Icc_left hy₀'_Z.1.1).trans hs_star_sub_Ioo
  set My₀ : Set ℝ := matchingSection (matchingSet f W) y₀ ∩ D
  set My₀' : Set ℝ := matchingSection (matchingSet f W) y₀' ∩ D
  set Ms : Set ℝ := matchingSection (matchingSet f W) s_star ∩ D
  set A' : Set ℝ := Ms \ My₀'
  set B' : Set ℝ := My₀' \ Ms
  have hMy₀'_meas : MeasurableSet My₀' := measurableSet_matchingSection_inter f W
    (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hy₀'_Ioo)) hW_cont
  have hMs_meas : MeasurableSet Ms := measurableSet_matchingSection_inter f W
    (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hs_star_Ioo)) hW_cont
  have hA'_meas : MeasurableSet A' := hMs_meas.diff hMy₀'_meas
  have hB'_meas : MeasurableSet B' := hMy₀'_meas.diff hMs_meas
  have h_term1 := term1_nonpos_of_lspm μ hf_cont hf1_cont hf12_cont hf1_deriv hf1_pos hf12_pos
    hf1_lspm hf12_lspm hW_cont hx hy₀'_Ioo hs_star_Ioo hy₀'_lt_s_star.le (by linarith [hg'_y₀'])
  have h_psi_int : IntegrableOn (fun z => f_1 s_star x - f_1 s_star z) D μ :=
    continuousOn_Icc_integrableOn
      ((continuousOn_const (c := f_1 s_star x)).sub
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hs_star_Ioo)))
  have h_decomp :
      ∫ z in Ms, (f_1 s_star x - f_1 s_star z) ∂μ =
        ∫ z in My₀', (f_1 s_star x - f_1 s_star z) ∂μ +
          ∫ z in A', (f_1 s_star x - f_1 s_star z) ∂μ -
          ∫ z in B', (f_1 s_star x - f_1 s_star z) ∂μ := by
    let ψ : ℝ → ℝ := fun z => f_1 s_star x - f_1 s_star z
    have h1 : ∫ z in Ms, ψ z ∂μ = ∫ z in D, Ms.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hMs_meas, Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    have h2 : ∫ z in My₀', ψ z ∂μ = ∫ z in D, My₀'.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hMy₀'_meas, Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    have h3 : ∫ z in A', ψ z ∂μ = ∫ z in D, A'.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hA'_meas,
        Set.inter_eq_self_of_subset_right (Set.sdiff_subset.trans Set.inter_subset_right)]
    have h4 : ∫ z in B', ψ z ∂μ = ∫ z in D, B'.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hB'_meas,
        Set.inter_eq_self_of_subset_right (Set.sdiff_subset.trans Set.inter_subset_right)]
    have h_pt : (fun z => Ms.indicator ψ z) =
        fun z => (My₀'.indicator ψ z + A'.indicator ψ z) - B'.indicator ψ z := by
      ext z
      by_cases hzs : z ∈ Ms <;> by_cases hzy : z ∈ My₀' <;>
        simp [Set.indicator, A', B', hzs, hzy]
    have hMy₀'_int : IntegrableOn (fun z => My₀'.indicator ψ z) D μ :=
      h_psi_int.indicator hMy₀'_meas
    have hA'_int_i : IntegrableOn (fun z => A'.indicator ψ z) D μ :=
      h_psi_int.indicator hA'_meas
    have hB'_int_i : IntegrableOn (fun z => B'.indicator ψ z) D μ :=
      h_psi_int.indicator hB'_meas
    have h_add_int : IntegrableOn (fun z => My₀'.indicator ψ z + A'.indicator ψ z) D μ :=
      hMy₀'_int.add hA'_int_i
    change ∫ z in Ms, ψ z ∂μ =
      ∫ z in My₀', ψ z ∂μ + ∫ z in A', ψ z ∂μ - ∫ z in B', ψ z ∂μ
    rw [h1, h2, h3, h4, h_pt, integral_sub h_add_int hB'_int_i,
      integral_add hMy₀'_int hA'_int_i]
  have h_B'_nonneg : 0 ≤ ∫ z in B', (f_1 s_star x - f_1 s_star z) ∂μ := by
    refine setIntegral_nonneg hB'_meas fun z hzB => ?_
    have hzD : z ∈ D := hzB.1.2
    have hzx : z < x := by
      by_contra! hxz
      have h_mon : surplus f W y₀' z ≤ surplus f W s_star z := by
        have hS_cont : ContinuousOn (fun u => surplus f W u z) (Set.Icc y₀' s_star) :=
          ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun u hu => ⟨Set.Ioo_subset_Icc_self (hy₀'_s_sub_Ioo hu), hzD⟩).sub
            (hW_cont.mono (hy₀'_s_sub_Ioo.trans Set.Ioo_subset_Icc_self))).sub
            (continuousOn_const (c := W z))
        have hS_deriv : DifferentiableOn ℝ (fun u => surplus f W u z)
            (interior (Set.Icc y₀' s_star)) := fun u hu =>
          (hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell
            (hy₀'_s_sub_Ioo (interior_subset hu)) hzD
            (hzero u (hy₀'_s_sub_Ioo (interior_subset hu)))).differentiableAt.differentiableWithinAt
        have hS_nonneg : ∀ u ∈ interior (Set.Icc y₀' s_star),
            0 ≤ deriv (fun s => surplus f W s z) u := fun u hu => by
          have hu_Icc : u ∈ Set.Icc y₀' s_star := interior_subset hu
          have hu_Ioo : u ∈ I := hy₀'_s_sub_Ioo hu_Icc
          rw [(hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell hu_Ioo hzD
            (hzero u hu_Ioo)).deriv]
          have h1 : 0 ≤ f_1 u z - f_1 u x := by
            rw [f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hu_Ioo
              (Set.Ioo_subset_Icc_self hx) hzD hxz,
              intervalIntegral.integral_of_le hxz]
            exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
              hf12_nonneg_I_D u hu_Ioo t ⟨hx.1.le.trans ht.1.le, ht.2.trans hzD.2⟩
          have h2 : 0 ≤ g' u := hg'_nonneg_between u hu_Icc
          dsimp [g'] at h2
          linarith
        have h_diff := (convex_Icc y₀' s_star).mul_sub_le_image_sub_of_le_deriv
          hS_cont hS_deriv hS_nonneg y₀' (left_mem_Icc.2 hy₀'_lt_s_star.le)
          s_star (right_mem_Icc.2 hy₀'_lt_s_star.le) hy₀'_lt_s_star.le
        linarith
      exact hzB.2 ⟨hzB.1.1.trans h_mon, hzD⟩
    rw [sub_nonneg, ← sub_nonneg,
      f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo hzD
        (Set.Ioo_subset_Icc_self hx) hzx.le,
      intervalIntegral.integral_of_le hzx.le]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
      hf12_nonneg_I_D s_star hs_star_Ioo t ⟨hzD.1.trans ht.1.le, ht.2.trans hx.2.le⟩
  have h_A'_bound : ∀ z ∈ A', f_1 s_star x - f_1 s_star z ≤ 2 * g' s_star := by
    intro z hzA
    have hzD : z ∈ D := hzA.1.2
    by_cases hzx : x ≤ z
    · have hle0 : f_1 s_star x - f_1 s_star z ≤ 0 := by
        rw [sub_nonpos, ← sub_nonneg,
          f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo
            (Set.Ioo_subset_Icc_self hx) hzD hzx,
          intervalIntegral.integral_of_le hzx]
        exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
          hf12_nonneg_I_D s_star hs_star_Ioo t ⟨hx.1.le.trans ht.1.le, ht.2.trans hzD.2⟩
      exact hle0.trans (by linarith [hs_star_pos])
    · push Not at hzx
      have hz_cut_lt : z_cut < z := by
        by_contra! h_le_zcut
        have hz_c : z ∈ Set.Icc lo z_cut := ⟨hzD.1, h_le_zcut⟩
        have h_decr : surplus f W s_star z ≤ surplus f W y₀' z := by
          have hS_cont : ContinuousOn (fun u => surplus f W u z) (Set.Icc y₀' s_star) :=
            ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun u hu => ⟨Set.Ioo_subset_Icc_self (hy₀'_s_sub_Ioo hu), hzD⟩).sub
              (hW_cont.mono (hy₀'_s_sub_Ioo.trans Set.Ioo_subset_Icc_self))).sub
              (continuousOn_const (c := W z))
          have hS_deriv : DifferentiableOn ℝ (fun u => surplus f W u z)
              (interior (Set.Icc y₀' s_star)) := fun u hu =>
            (hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell
              (hy₀'_s_sub_Ioo (interior_subset hu)) hzD
              (hzero u (hy₀'_s_sub_Ioo (interior_subset hu)))).differentiableAt.differentiableWithinAt
          have hS_nonpos : ∀ u ∈ interior (Set.Icc y₀' s_star),
              deriv (fun s => surplus f W s z) u ≤ 0 := fun u hu => by
            have hu_Icc : u ∈ Set.Icc y₀' s_star := interior_subset hu
            have hu_Ioo : u ∈ I := hy₀'_s_sub_Ioo hu_Icc
            have hu_δ : u ∈ Set.Icc y₀ (y₀ + δ) :=
              ⟨hy₀'_δ.1.trans hu_Icc.1, hu_Icc.2.trans hs_star_δ.2⟩
            have hu_dist1 : dist (u, z) (y₀, z) < δ₁a := by
              have h_le : dist (u, z) (y₀, z) = |u - y₀| := by
                rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
              rw [h_le, abs_of_nonneg (sub_nonneg.2 hu_δ.1)]
              have h_d : δ₁ ≤ δ₁a / 2 := (min_le_right _ _).trans (min_le_left _ _)
              linarith [hu_δ.2, hδ_le₁]
            have hu_dist2 : dist u y₀ < δ₁b := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu_δ.1)]
              have h_d : δ₁ ≤ δ₁b / 2 := (min_le_right _ _).trans (min_le_right _ _)
              linarith [hu_δ.2, hδ_le₁]
            have h_uc := hδ₁a (u, z) ⟨Set.Ioo_subset_Icc_self hu_Ioo, hz_c⟩
              (y₀, z) ⟨hy₀_D, hz_c⟩ hu_dist1
            have h_f1_zcut : f_1 y₀ z ≤ f_1 y₀ z_cut := by
              rw [← sub_nonneg,
                f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hy₀_Ioo hzD
                  (Set.Ioo_subset_Icc_self hz_cut_Ioo) h_le_zcut,
                intervalIntegral.integral_of_le h_le_zcut]
              exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
                hf12_nonneg_I_D y₀ hy₀_Ioo t ⟨hzD.1.trans ht.1.le, ht.2.trans hz_cut_Ioo.2.le⟩
            have h_f1_u : f_1 u z - f_1 u x ≤ -(c₀ / 2) := by
              rw [Real.dist_eq] at h_uc
              linarith [(abs_lt.1 h_uc).1, h_f1_zcut]
            have h_g'_u : g' u < c₀ / 4 := by
              have hg_lt := hδ₁b hu_Ioo hu_dist2
              rw [hg'_y₀, Real.dist_eq, sub_zero] at hg_lt
              exact (abs_lt.1 hg_lt).2
            rw [(hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell hu_Ioo hzD
              (hzero u hu_Ioo)).deriv]
            dsimp [g'] at h_g'_u
            linarith
          have h_diff := (convex_Icc y₀' s_star).image_sub_le_mul_sub_of_deriv_le
            hS_cont hS_deriv hS_nonpos y₀' (left_mem_Icc.2 hy₀'_lt_s_star.le)
            s_star (right_mem_Icc.2 hy₀'_lt_s_star.le) hy₀'_lt_s_star.le
          linarith
        have h_neg_y : surplus f W y₀' z < 0 := by
          by_contra! h0; exact hzA.2 ⟨h0, hzD⟩
        exact ((h_decr.trans_lt h_neg_y).not_ge hzA.1.1).elim
      have hS_cont : ContinuousOn (fun u => surplus f W u z) (Set.Icc y₀' s_star) :=
        ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun u hu => ⟨Set.Ioo_subset_Icc_self (hy₀'_s_sub_Ioo hu), hzD⟩).sub
          (hW_cont.mono (hy₀'_s_sub_Ioo.trans Set.Ioo_subset_Icc_self))).sub
          (continuousOn_const (c := W z))
      have hS_deriv : ∀ u ∈ Set.Ioo y₀' s_star,
          HasDerivAt (fun s => surplus f W s z)
            (f_1 u z - bellmanDerivExpr p f f_1 μ W lo hi u) u := fun u hu =>
        hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell
          (hy₀'_s_sub_Ioo (Set.Ioo_subset_Icc_self hu)) hzD
          (hzero u (hy₀'_s_sub_Ioo (Set.Ioo_subset_Icc_self hu)))
      obtain ⟨u₀, hu₀_mem, hu₀_slope⟩ := exists_hasDerivAt_eq_slope (fun s => surplus f W s z)
        (fun u => f_1 u z - bellmanDerivExpr p f f_1 μ W lo hi u) hy₀'_lt_s_star hS_cont hS_deriv
      have hu₀_Ioo : u₀ ∈ I := hy₀'_s_sub_Ioo (Set.Ioo_subset_Icc_self hu₀_mem)
      have h_pos_diff : 0 < (surplus f W s_star z - surplus f W y₀' z) / (s_star - y₀') := by
        have h_neg_y : surplus f W y₀' z < 0 := by
          by_contra! h0; exact hzA.2 ⟨h0, hzD⟩
        have hz_s : 0 ≤ surplus f W s_star z := hzA.1.1
        exact div_pos (by linarith) (sub_pos.2 hy₀'_lt_s_star)
      have h_u₀_bound : f_1 u₀ x - f_1 u₀ z < g' s_star := by
        have h_lt : f_1 u₀ x - f_1 u₀ z < g' u₀ := by dsimp [g']; linarith [hu₀_slope, h_pos_diff]
        exact h_lt.trans_le (hs_star_max ⟨hy₀'_Z.1.1.trans hu₀_mem.1.le, hu₀_mem.2.le.trans hs_star_mem.2⟩)
      have hu₀_δ₁ : u₀ ∈ Set.Icc y₀ (y₀ + δ₁) :=
        ⟨hy₀'_δ.1.trans hu₀_mem.1.le, hu₀_mem.2.le.trans (hs_star_δ.2.trans (by linarith [hδ_le₁]))⟩
      have hs_star_δ₁ : s_star ∈ Set.Icc y₀ (y₀ + δ₁) :=
        ⟨hs_star_δ.1, hs_star_δ.2.trans (by linarith [hδ_le₁])⟩
      have h_int_cmp : ∫ t in z..x, f_12 s_star t ≤ ∫ t in z..x, (2 * f_12 u₀ t) := by
        rw [intervalIntegral.integral_of_le hzx.le, intervalIntegral.integral_of_le hzx.le]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht => ?_
        · exact (continuousOn_Icc_integrableOn
            ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hs_star_Ioo)).mono
              (Set.Icc_subset_Icc (hz_cut_lo.le.trans hz_cut_lt.le) hx.2.le))).mono_set
            Set.Ioc_subset_Icc_self
        · exact ((continuousOn_Icc_integrableOn
            ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hu₀_Ioo)).mono
              (Set.Icc_subset_Icc (hz_cut_lo.le.trans hz_cut_lt.le) hx.2.le))).mono_set
            Set.Ioc_subset_Icc_self).const_mul 2
        · have ht_rect : (u₀, t) ∈ K_rect :=
            ⟨hu₀_δ₁, ⟨hz_cut_lt.le.trans ht.1.le, ht.2⟩⟩
          have hs_rect : (s_star, t) ∈ K_rect :=
            ⟨hs_star_δ₁, ⟨hz_cut_lt.le.trans ht.1.le, ht.2⟩⟩
          have h_dist : dist (s_star, t) (u₀, t) < δ₂ := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
            have h_abs : |s_star - u₀| ≤ δ := by
              rw [abs_of_nonneg (sub_nonneg.2 hu₀_mem.2.le)]
              linarith [hs_star_δ.2, hy₀'_δ.1, hu₀_mem.1]
            exact h_abs.trans_lt hδ_lt₂
          have h_f12_diff := hδ₂ (s_star, t) hs_rect (u₀, t) ht_rect h_dist
          rw [Real.dist_eq] at h_f12_diff
          have h_min_le := hp_min ht_rect
          dsimp [Function.uncurry, m₁₂] at h_f12_diff h_min_le
          linarith [(abs_lt.1 h_f12_diff).2]
      have h_lhs_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo
        hzD (Set.Ioo_subset_Icc_self hx) hzx.le
      have h_rhs_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hu₀_Ioo
        hzD (Set.Ioo_subset_Icc_self hx) hzx.le
      rw [← h_lhs_eq, intervalIntegral.integral_const_mul, ← h_rhs_eq] at h_int_cmp
      linarith
  have h_A'_int : ∫ z in A', (f_1 s_star x - f_1 s_star z) ∂μ ≤
      (2 * g' s_star) * μ.real A' := by
    have h_sub_Icc : A' ⊆ D := Set.sdiff_subset.trans Set.inter_subset_right
    have h_const_fin : μ A' ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono h_sub_Icc) measure_Icc_lt_top).ne
    have h_mono := setIntegral_mono_on (h_psi_int.mono_set h_sub_Icc)
      (integrableOn_const (C := 2 * g' s_star) (hs := h_const_fin)) hA'_meas h_A'_bound
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h_mono
  have h_A'_meas_lt : 2 * p.kappa * μ.real A' < p.r := by
    have hsd_tri : A' ⊆ symmDiff Ms My₀ ∪ symmDiff My₀ My₀' := fun z hz => by
      by_cases hzy : z ∈ My₀
      · exact Or.inr (Or.inl ⟨hzy, hz.2⟩)
      · exact Or.inl (Or.inl ⟨hz.1, hzy⟩)
    have h_sd_s : μ.real (symmDiff Ms My₀) < p.r / (4 * p.kappa) := by
      have h_dist : dist s_star y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs_star_δ.1)]
        linarith [hs_star_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hs_star_Ioo) h_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)]
        at h_lt
      exact h_lt
    have h_sd_y : μ.real (symmDiff My₀ My₀') < p.r / (4 * p.kappa) := by
      have h_dist : dist y₀' y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy₀'_δ.1)]
        linarith [hy₀'_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hy₀'_Ioo) h_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg),
        symmDiff_comm] at h_lt
      exact h_lt
    have h_union_sub : symmDiff Ms My₀ ∪ symmDiff My₀ My₀' ⊆ D :=
      Set.union_subset
        (fun _ hz => by rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2)
        (fun _ hz => by rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.2)
    have h_union_fin : μ (symmDiff Ms My₀ ∪ symmDiff My₀ My₀') ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono h_union_sub) measure_Icc_lt_top).ne
    have h_sub_real : μ.real A' ≤ μ.real (symmDiff Ms My₀) + μ.real (symmDiff My₀ My₀') :=
      (measureReal_mono hsd_tri h_union_fin).trans (measureReal_union_le _ _)
    have h_sum_lt : μ.real A' < p.r / (2 * p.kappa) := by
      have hk : 0 < p.kappa := p.kappa_pos
      have : p.r / (4 * p.kappa) + p.r / (4 * p.kappa) = p.r / (2 * p.kappa) := by
        field_simp [hk.ne']; ring
      linarith
    have h_mul : μ.real A' * (2 * p.kappa) < p.r :=
      (lt_div_iff₀ (mul_pos (by norm_num) p.kappa_pos)).1 h_sum_lt
    linarith
  have h_main_eq : (p.r + p.kappa * μ.real Ms) * g' s_star =
      p.r * f_1 s_star x + p.kappa * ∫ z in Ms, (f_1 s_star x - f_1 s_star z) ∂μ := by
    unfold g' bellmanDerivExpr
    have hden_pos : 0 < p.r + p.kappa * μ.real Ms := bellmanDerivExpr_denom_pos p μ Ms
    have hf1_int : IntegrableOn (fun z => f_1 s_star z) Ms μ :=
      (continuousOn_Icc_integrableOn
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hs_star_Ioo))).mono_set
        Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ : ℝ => f_1 s_star x) Ms μ :=
      integrableOn_const (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
        (by simp)
    rw [mul_sub, mul_div_cancel₀ _ hden_pos.ne', integral_sub hc_int hf1_int,
      setIntegral_const, smul_eq_mul]
    ring
  have h_neg_term1 : p.r * f_1 s_star x + p.kappa * ∫ z in My₀', (f_1 s_star x - f_1 s_star z) ∂μ ≤ 0 := by
    have h_neg_int : ∫ z in My₀', (f_1 s_star x - f_1 s_star z) ∂μ =
        - ∫ z in My₀', (f_1 s_star z - f_1 s_star x) ∂μ := by
      rw [← integral_neg]; congr 1; ext z; ring
    rw [h_neg_int]
    linarith
  have h_final : (p.r + p.kappa * μ.real Ms) * g' s_star ≤ (2 * p.kappa * μ.real A') * g' s_star := by
    rw [h_main_eq, h_decomp]
    have hk := p.kappa_pos.le
    nlinarith [mul_le_mul_of_nonneg_left h_A'_int hk, mul_le_mul_of_nonneg_left h_B'_nonneg hk]
  have h_div := le_of_mul_le_mul_right h_final hs_star_pos
  have hm_nonneg : 0 ≤ p.kappa * μ.real Ms := mul_nonneg p.kappa_pos.le ENNReal.toReal_nonneg
  linarith

/-- **Shimer & Smith (2000), Theorem 1 (Convex Matching Sections under Log-Supermodularity)**:
Under log-supermodularity of `(f, f_1, f_{12})`, every matching section on `[lo, hi]` is convex. -/
theorem convexSections_of_logSupermodular {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hlo : lo ≤ hi)
    (hf_sym : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y = f y x)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_12 u t)
    (hf1_lspm : LogSupermodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lspm : LogSupermodularOn f_12 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hzero : ∀ u ∈ Set.Ioo lo hi, μ {z ∈ Set.Icc lo hi | surplus f W u z = 0} = 0) :
    HasConvexSectionsOn (matchingSet f W) (Set.Icc lo hi) (Set.Icc lo hi) := by
  have hqc := surplus_quasiconcave_of_logSupermodular hlo hf_sym hf_cont hf1_cont hf12_cont
    hf_deriv hf1_deriv hf1_pos hf12_pos hf1_lspm hf12_lspm hW_cont hBell hzero
  intro x hx
  rw [Set.ordConnected_iff]
  rintro y₁ ⟨hy₁M, hy₁D⟩ y₂ ⟨hy₂M, hy₂D⟩ hy₁₂ z hz
  have h1 : 0 ≤ surplus f W x y₁ := hy₁M
  have h2 : 0 ≤ surplus f W x y₂ := hy₂M
  refine ⟨?_, Set.Icc_subset_Icc hy₁D.1 hy₂D.2 hz⟩
  exact (le_min h1 h2).trans (hqc x hx y₁ hy₁D y₂ hy₂D z hz)

/-- **Theorem 1 (Strict Single-Crossing Variant via `quasiconcave_of_deriv_single_crossing`)**:
When `u ↦ f_12 u x / f_1 u x` is strictly increasing on `(lo, hi)` and zero-surplus boundaries
are empty at interior stationary points (so `M(u)` is locally constant there), the net-surplus
derivative satisfies strict single crossing and `quasiconcave_of_deriv_single_crossing` yields
connected upper-contour sets, quasiconcavity, and unique strict interior maxima. -/
theorem surplus_quasiconcave_of_strict_logSupermodular {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi x : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hx : x ∈ Set.Ioo lo hi)
    (hf_sym : ∀ u ∈ Set.Icc lo hi, ∀ v ∈ Set.Icc lo hi, f u v = f v u)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_12 u t)
    (hf12_lspm : LogSupermodularOn f_12 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hstrict : StrictMonoOn (fun u => f_12 u x / f_1 u x) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hzero : ∀ u ∈ Set.Ioo lo hi, μ {z ∈ Set.Icc lo hi | surplus f W u z = 0} = 0)
    (hno_zero_stat : ∀ y₀ ∈ Set.Ioo lo hi,
      f_1 y₀ x - bellmanDerivExpr p f f_1 μ W lo hi y₀ = 0 →
        ∀ z ∈ Set.Icc lo hi, surplus f W y₀ z ≠ 0) :
    (∀ c : ℝ, {y | y ∈ Set.Icc lo hi ∧ c ≤ surplus f W x y}.OrdConnected) ∧
      (∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc y₁ y₂,
        min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y) ∧
      ∀ y₀ ∈ Set.Ioo lo hi,
        f_1 y₀ x - bellmanDerivExpr p f f_1 μ W lo hi y₀ = 0 →
          ∀ y ∈ Set.Icc lo hi, y ≠ y₀ → surplus f W x y < surplus f W x y₀ := by
  set D := Set.Icc lo hi
  set I := Set.Ioo lo hi
  have hg_cont : ContinuousOn (fun y => surplus f W x y) D :=
    ((continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx)).sub
      (continuousOn_const (c := W x))).sub hW_cont
  set g' : ℝ → ℝ := fun u => f_1 u x - bellmanDerivExpr p f f_1 μ W lo hi u
  have hg_deriv : ∀ y ∈ I, HasDerivAt (fun t => surplus f W x t) (g' y) y :=
    fun y hy => hasDerivAt_surplus_snd hf_sym hf_cont hf1_cont hf_deriv hW_cont hBell
      (Set.Ioo_subset_Icc_self hx) hy (hzero y hy)
  refine quasiconcave_of_deriv_single_crossing hg_cont hg_deriv fun y₀ hy₀ hg'y₀ => ?_
  have hno_z := hno_zero_stat y₀ hy₀ hg'y₀
  have hS_cont : ContinuousOn (fun z => |surplus f W y₀ z|) D :=
    (((continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hy₀)).sub
      (continuousOn_const (c := W y₀))).sub hW_cont).abs
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨x, Set.Ioo_subset_Icc_self hx⟩ hS_cont
  set ε₀ : ℝ := |surplus f W y₀ z_min|
  have hε₀_pos : 0 < ε₀ := abs_pos.2 (hno_z z_min hz_min_mem)
  have hS_uc : UniformContinuousOn (fun q : ℝ × ℝ => surplus f W q.1 q.2) (D ×ˢ D) := by
    refine (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
    exact ((hf_cont.sub (hW_cont.comp continuousOn_fst fun _ h => h.1)).sub
      (hW_cont.comp continuousOn_snd fun _ h => h.2))
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 hS_uc ε₀ hε₀_pos
  set δ : ℝ := min (min (y₀ - lo) (hi - y₀)) (δ_uc / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.2 hy₀.1) (sub_pos.2 hy₀.2)) (half_pos hδ_uc_pos)
  have hδ_lt_uc : δ < δ_uc := (min_le_right _ _).trans_lt (half_lt_self hδ_uc_pos)
  have hIoo_sub_I : ∀ t, t ∈ Set.Ioo (y₀ - δ) (y₀ + δ) → t ∈ I := fun t ht => by
    have h1 : δ ≤ y₀ - lo := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ hi - y₀ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hM_const : ∀ t ∈ Set.Ioo (y₀ - δ) (y₀ + δ),
      matchingSection (matchingSet f W) t ∩ D = matchingSection (matchingSet f W) y₀ ∩ D := by
    intro t ht
    have htD : t ∈ D := Set.Ioo_subset_Icc_self (hIoo_sub_I t ht)
    have hy₀D : y₀ ∈ D := Set.Ioo_subset_Icc_self hy₀
    ext z
    simp only [Set.mem_inter_iff, mem_matchingSection, mem_matchingSet]
    constructor <;> rintro ⟨hzS, hzD⟩
    · refine ⟨?_, hzD⟩
      have h_dist : dist (t, z) (y₀, z) < δ_uc := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
        have : |t - y₀| < δ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact this.trans hδ_lt_uc
      have h_diff := hδ_uc (t, z) ⟨htD, hzD⟩ (y₀, z) ⟨hy₀D, hzD⟩ h_dist
      rw [Real.dist_eq] at h_diff
      have h_abs := hz_min hzD
      dsimp [ε₀] at h_diff h_abs
      have h_lt := (abs_lt.1 h_diff).2
      rcases lt_or_gt_of_ne (hno_z z hzD) with hneg | hpos
      · have : |surplus f W y₀ z| = - surplus f W y₀ z := abs_of_neg hneg
        linarith
      · exact hpos.le
    · refine ⟨?_, hzD⟩
      have h_dist : dist (t, z) (y₀, z) < δ_uc := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
        have : |t - y₀| < δ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact this.trans hδ_lt_uc
      have h_diff := hδ_uc (t, z) ⟨htD, hzD⟩ (y₀, z) ⟨hy₀D, hzD⟩ h_dist
      rw [Real.dist_eq] at h_diff
      have h_abs := hz_min hzD
      dsimp [ε₀] at h_diff h_abs
      have h_pos_y₀ : |surplus f W y₀ z_min| ≤ surplus f W y₀ z := by
        rwa [abs_of_nonneg hzS] at h_abs
      have h_gt := (abs_lt.1 h_diff).1
      linarith
  have hM_meas_y₀ : MeasurableSet (matchingSection (matchingSet f W) y₀ ∩ D) :=
    measurableSet_matchingSection_inter f W
      (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hy₀)) hW_cont
  have hM_fin_y₀ : μ (matchingSection (matchingSet f W) y₀ ∩ D) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  have hfub_eq : ∀ u ∈ I,
      ∫ z in matchingSection (matchingSet f W) y₀ ∩ D, (f_1 u z - f_1 u x) ∂μ =
        ∫ t in I, f_12 u t * crossingKernel μ (matchingSection (matchingSet f W) y₀ ∩ D) x t ∂volume :=
    fun u hu => fubini_f1_diff_eq μ hM_meas_y₀ Set.inter_subset_right hf1_cont hf12_cont
      hf1_deriv hx hu
  have hy₀_bell :
      (p.r / p.kappa) * f_1 y₀ x =
        ∫ z in matchingSection (matchingSet f W) y₀ ∩ D, (f_1 y₀ z - f_1 y₀ x) ∂μ := by
    have hden_pos : 0 < p.r + p.kappa * μ.real (matchingSection (matchingSet f W) y₀ ∩ D) :=
      bellmanDerivExpr_denom_pos p μ _
    have h_eq0 : f_1 y₀ x = bellmanDerivExpr p f f_1 μ W lo hi y₀ := by linarith [hg'y₀]
    unfold bellmanDerivExpr at h_eq0
    rw [eq_div_iff hden_pos.ne'] at h_eq0
    have hf1_int : IntegrableOn (fun z => f_1 y₀ z) (matchingSection (matchingSet f W) y₀ ∩ D) μ :=
      (continuousOn_Icc_integrableOn
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hy₀))).mono_set
        Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ : ℝ => f_1 y₀ x) (matchingSection (matchingSet f W) y₀ ∩ D) μ :=
      integrableOn_const hM_fin_y₀ (by simp)
    rw [integral_sub hf1_int hc_int, setIntegral_const, smul_eq_mul, div_mul_eq_mul_div,
      div_eq_iff p.kappa_pos.ne']
    linarith
  refine ⟨δ, hδ_pos, fun t ht => ?_, fun t ht => ?_⟩
  · have ht_I : t ∈ I := hIoo_sub_I t ⟨ht.1, ht.2.trans (by linarith)⟩
    have hMt := hM_const t ⟨ht.1, ht.2.trans (by linarith)⟩
    by_contra! h_le0
    have hden_pos : 0 < p.r + p.kappa * μ.real (matchingSection (matchingSet f W) t ∩ D) :=
      bellmanDerivExpr_denom_pos p μ _
    have ht_bell : (p.r / p.kappa) * f_1 t x ≤
        ∫ z in matchingSection (matchingSet f W) y₀ ∩ D, (f_1 t z - f_1 t x) ∂μ := by
      have h1 : f_1 t x ≤ bellmanDerivExpr p f f_1 μ W lo hi t := by linarith [h_le0]
      unfold bellmanDerivExpr at h1
      rw [le_div_iff₀ hden_pos, hMt] at h1
      have hf1_int : IntegrableOn (fun z => f_1 t z) (matchingSection (matchingSet f W) y₀ ∩ D) μ :=
        (continuousOn_Icc_integrableOn
          (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self ht_I))).mono_set
          Set.inter_subset_right
      have hc_int : IntegrableOn (fun _ : ℝ => f_1 t x) (matchingSection (matchingSet f W) y₀ ∩ D) μ :=
        integrableOn_const hM_fin_y₀ (by simp)
      rw [integral_sub hf1_int hc_int, setIntegral_const, smul_eq_mul, div_mul_eq_mul_div,
        div_le_iff₀ p.kappa_pos]
      linarith
    set c_t : ℝ := (p.r / p.kappa) * (f_1 t x / f_12 t x)
    have hf12_tx_pos : 0 < f_12 t x := hf12_pos t ht_I x hx
    have hc_t_nonneg : 0 ≤ c_t :=
      mul_nonneg (div_nonneg p.hr.le p.kappa_pos.le)
        (div_nonneg (hf1_pos t ht_I x hx).le hf12_tx_pos.le)
    have hc_t_le : c_t * f_12 t x ≤
        ∫ u in I, f_12 t u * crossingKernel μ (matchingSection (matchingSet f W) y₀ ∩ D) x u ∂volume := by
      have hmul : c_t * f_12 t x = (p.r / p.kappa) * f_1 t x := by
        dsimp [c_t]; field_simp [hf12_tx_pos.ne']
      rw [hmul, ← hfub_eq t ht_I]
      exact ht_bell
    have h_cross := lspm_crossing_integral_ge μ hc_t_nonneg hM_fin_y₀ hf12_cont hf12_pos hf12_lspm
      hx ht_I hy₀ ht.2.le hc_t_le
    rw [← hfub_eq y₀ hy₀, ← hy₀_bell] at h_cross
    have h_str := hstrict ht_I hy₀ ht.2
    have hf1_t_pos : 0 < f_1 t x := hf1_pos t ht_I x hx
    have hf1_y_pos : 0 < f_1 y₀ x := hf1_pos y₀ hy₀ x hx
    have h_mul : f_12 t x * f_1 y₀ x < f_12 y₀ x * f_1 t x := by
      rwa [div_lt_div_iff₀ hf1_t_pos hf1_y_pos] at h_str
    have h_contra : (p.r / p.kappa) * f_1 y₀ x < c_t * f_12 y₀ x := by
      dsimp [c_t]
      have hdiv : f_1 y₀ x < (f_1 t x / f_12 t x) * f_12 y₀ x := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hf12_tx_pos, mul_comm (f_1 y₀ x), mul_comm (f_1 t x)]
        exact h_mul
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hdiv (div_pos p.hr p.kappa_pos)
    linarith
  · have ht_I : t ∈ I := hIoo_sub_I t ⟨by linarith [ht.1, hδ_pos], ht.2⟩
    have hMt := hM_const t ⟨by linarith [ht.1, hδ_pos], ht.2⟩
    set c_y : ℝ := (p.r / p.kappa) * (f_1 y₀ x / f_12 y₀ x)
    have hf12_yx_pos : 0 < f_12 y₀ x := hf12_pos y₀ hy₀ x hx
    have hc_y_nonneg : 0 ≤ c_y :=
      mul_nonneg (div_nonneg p.hr.le p.kappa_pos.le)
        (div_nonneg (hf1_pos y₀ hy₀ x hx).le hf12_yx_pos.le)
    have hc_y_le : c_y * f_12 y₀ x ≤
        ∫ u in I, f_12 y₀ u * crossingKernel μ (matchingSection (matchingSet f W) y₀ ∩ D) x u ∂volume := by
      have hmul : c_y * f_12 y₀ x = (p.r / p.kappa) * f_1 y₀ x := by
        dsimp [c_y]; field_simp [hf12_yx_pos.ne']
      rw [hmul, ← hfub_eq y₀ hy₀, hy₀_bell]
    have h_cross := lspm_crossing_integral_ge μ hc_y_nonneg hM_fin_y₀ hf12_cont hf12_pos hf12_lspm
      hx hy₀ ht_I ht.1.le hc_y_le
    rw [← hfub_eq t ht_I] at h_cross
    have h_str := hstrict hy₀ ht_I ht.1
    have hf1_t_pos : 0 < f_1 t x := hf1_pos t ht_I x hx
    have hf1_y_pos : 0 < f_1 y₀ x := hf1_pos y₀ hy₀ x hx
    have h_mul : f_12 y₀ x * f_1 t x < f_12 t x * f_1 y₀ x := by
      rwa [div_lt_div_iff₀ hf1_y_pos hf1_t_pos] at h_str
    have h_lt : (p.r / p.kappa) * f_1 t x < c_y * f_12 t x := by
      dsimp [c_y]
      have hdiv : f_1 t x < (f_1 y₀ x / f_12 y₀ x) * f_12 t x := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hf12_yx_pos, mul_comm (f_1 t x), mul_comm (f_1 y₀ x)]
        exact h_mul
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hdiv (div_pos p.hr p.kappa_pos)
    have h_int_gt : (p.r / p.kappa) * f_1 t x <
        ∫ z in matchingSection (matchingSet f W) t ∩ D, (f_1 t z - f_1 t x) ∂μ := by
      rw [hMt]
      exact h_lt.trans_le h_cross
    have hden_pos : 0 < p.r + p.kappa * μ.real (matchingSection (matchingSet f W) t ∩ D) :=
      bellmanDerivExpr_denom_pos p μ _
    have hf1_int : IntegrableOn (fun z => f_1 t z) (matchingSection (matchingSet f W) t ∩ D) μ :=
      (continuousOn_Icc_integrableOn
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self ht_I))).mono_set
        Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ : ℝ => f_1 t x) (matchingSection (matchingSet f W) t ∩ D) μ :=
      integrableOn_const (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
        (by simp)
    rw [integral_sub hf1_int hc_int, setIntegral_const, smul_eq_mul, div_mul_eq_mul_div,
      div_lt_iff₀ p.kappa_pos] at h_int_gt
    unfold bellmanDerivExpr
    rw [sub_lt_zero, lt_div_iff₀ hden_pos]
    linarith

/-- **Shimer & Smith (2000), Theorem 1 (NAM Dual: Quasiconcavity under Submodularity & Log-Submodularity)**:
When `f` is symmetric and `C^2` with `f_1 > 0`, `f_12 < 0`, `f_1` log-submodular, and `-f_12`
log-submodular on `(lo, hi)^2`, net surplus `y ↦ surplus f W x y` is still quasiconcave on
`[lo, hi]` for every `x ∈ [lo, hi]`. -/
theorem surplus_quasiconcave_of_logSubmodular {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hlo : lo ≤ hi)
    (hf_sym : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y = f y x)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_neg : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, f_12 u t < 0)
    (hf1_lsub : LogSubmodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lsub : LogSubmodularOn (fun u t => - f_12 u t) (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hzero : ∀ u ∈ Set.Ioo lo hi, μ {z ∈ Set.Icc lo hi | surplus f W u z = 0} = 0) :
    ∀ x ∈ Set.Icc lo hi, ∀ y₁ ∈ Set.Icc lo hi, ∀ y₂ ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc y₁ y₂,
      min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y := by
  set D := Set.Icc lo hi
  set I := Set.Ioo lo hi
  refine surplus_quasiconcave_Icc_of_Ioo hlo hf_cont hW_cont fun hlo_lt x hx => ?_
  have hg_cont : ContinuousOn (fun y => surplus f W x y) D :=
    ((continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hx)).sub
      (continuousOn_const (c := W x))).sub hW_cont
  refine quasiconcave_of_Ioo hg_cont fun y₁ hy₁ y₂ hy₂ y hy => ?_
  by_contra! h_bad
  have hy₁₂ : y₁ < y₂ := by
    rcases lt_trichotomy y₁ y₂ with h | rfl | h
    · exact h
    · have : y = y₁ := le_antisymm hy.2 hy.1
      rw [this] at h_bad; exact ((min_le_left _ _).not_gt h_bad).elim
    · exact ((hy.1.trans hy.2).not_gt h).elim
  have hIcc₁₂_Ioo : Set.Icc y₁ y₂ ⊆ I := Set.Icc_subset_Ioo hy₁.1 hy₂.2
  have hIcc₁₂_D : Set.Icc y₁ y₂ ⊆ D := hIcc₁₂_Ioo.trans Set.Ioo_subset_Icc_self
  obtain ⟨y_m, hy_m_mem, hy_m_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨y₁, left_mem_Icc.2 hy₁₂.le⟩ (hg_cont.mono hIcc₁₂_D)
  set m : ℝ := surplus f W x y_m
  set S_min : Set ℝ := Set.Icc y₁ y₂ ∩ (fun u => surplus f W x u) ⁻¹' {m}
  have hS_closed : IsClosed S_min :=
    (hg_cont.mono hIcc₁₂_D).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set y₀ : ℝ := sSup S_min
  have hy₀_mem_S : y₀ ∈ S_min := hS_closed.csSup_mem ⟨y_m, ⟨hy_m_mem, rfl⟩⟩
    ⟨y₂, fun _ h => h.1.2⟩
  have hy₀_mem : y₀ ∈ Set.Icc y₁ y₂ := hy₀_mem_S.1
  have hy₀_val : surplus f W x y₀ = m := hy₀_mem_S.2
  have hm_lt : m < min (surplus f W x y₁) (surplus f W x y₂) := (hy_m_min hy).trans_lt h_bad
  have hy₀_ne₁ : y₀ ≠ y₁ := fun h => by
    rw [← h, hy₀_val] at hm_lt; exact (min_le_left _ _).not_gt hm_lt
  have hy₀_ne₂ : y₀ ≠ y₂ := fun h => by
    rw [← h, hy₀_val] at hm_lt; exact (min_le_right _ _).not_gt hm_lt
  have hy₀_Ioo₁₂ : y₀ ∈ Set.Ioo y₁ y₂ :=
    ⟨lt_of_le_of_ne hy₀_mem.1 hy₀_ne₁.symm, lt_of_le_of_ne hy₀_mem.2 hy₀_ne₂⟩
  have hy₀_Ioo : y₀ ∈ I := ⟨lt_trans hy₁.1 hy₀_Ioo₁₂.1, lt_trans hy₀_Ioo₁₂.2 hy₂.2⟩
  have hy₀_D : y₀ ∈ D := Set.Ioo_subset_Icc_self hy₀_Ioo
  have hm_lt_right : ∀ u ∈ Set.Ioc y₀ y₂, m < surplus f W x u := fun u hu => by
    have hu₁₂ : u ∈ Set.Icc y₁ y₂ := ⟨hy₀_mem.1.trans hu.1.le, hu.2⟩
    refine lt_of_le_of_ne (hy_m_min hu₁₂) fun heq => ?_
    exact hu.1.not_ge (le_csSup ⟨y₂, fun _ h => h.1.2⟩ ⟨hu₁₂, heq.symm⟩)
  set g' : ℝ → ℝ := fun u => f_1 u x - bellmanDerivExpr p f f_1 μ W lo hi u
  have hg'_deriv : ∀ u ∈ I, HasDerivAt (fun t => surplus f W x t) (g' u) u :=
    fun u hu => hasDerivAt_surplus_snd hf_sym hf_cont hf1_cont hf_deriv hW_cont hBell
      (Set.Ioo_subset_Icc_self hx) hu (hzero u hu)
  have hg'_y₀ : g' y₀ = 0 := by
    have hmin : IsLocalMin (fun t => surplus f W x t) y₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hy₀_Ioo₁₂] with t ht
      exact hy₀_val.symm ▸ hy_m_min (Set.Ioo_subset_Icc_self ht)
    exact hmin.hasDerivAt_eq_zero (hg'_deriv y₀ hy₀_Ioo)
  have hf1_x_cont : ContinuousOn (fun u => f_1 u x) I :=
    hf1_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => ⟨Set.Ioo_subset_Icc_self hu, Set.Ioo_subset_Icc_self hx⟩)
  have hg'_cont : ContinuousOn g' I :=
    hf1_x_cont.sub (bellmanDerivExpr_continuousOn hf_cont hf1_cont hW_cont hzero)
  have hf12_nonpos_I_D : ∀ u ∈ I, ∀ t ∈ D, f_12 u t ≤ 0 := fun u hu t ht =>
    (continuousOn_sign_Icc_of_Ioo hlo_lt hf12_cont hu t ht).2
      fun w hw => (hf12_neg u hu w hw).le
  set z_cut : ℝ := (x + hi) / 2
  have hz_cut_x : x < z_cut := by dsimp [z_cut]; linarith [hx.2]
  have hz_cut_hi : z_cut < hi := by dsimp [z_cut]; linarith [hx.2]
  have hz_cut_Ioo : z_cut ∈ I := ⟨hx.1.trans hz_cut_x, hz_cut_hi⟩
  have hc₀_pos : 0 < f_1 y₀ x - f_1 y₀ z_cut := by
    have h_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hy₀_Ioo
      (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hz_cut_Ioo) hz_cut_x.le
    have h_neg : ∫ t in x..z_cut, f_12 y₀ t < 0 := by
      rw [← neg_pos, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_pos hz_cut_x
        ((continuousOn_uncurry_fst hf12_cont hy₀_D).neg.mono
          (Set.Icc_subset_Icc hx.1.le hz_cut_hi.le))
        (fun t ht => neg_nonneg.2 (hf12_nonpos_I_D y₀ hy₀_Ioo t ⟨hx.1.le.trans ht.1.le, ht.2.trans hz_cut_hi.le⟩))
        ⟨(x + z_cut) / 2, ⟨by linarith [hz_cut_x], by linarith [hz_cut_x]⟩,
          neg_pos.2 (hf12_neg y₀ hy₀_Ioo _ ⟨by linarith [hx.1, hz_cut_x], by linarith [hz_cut_x, hz_cut_hi]⟩)⟩
    linarith [h_eq, h_neg]
  set c₀ : ℝ := f_1 y₀ x - f_1 y₀ z_cut
  have h_diff_uc : UniformContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x - f_1 q.1 q.2)
      (D ×ˢ Set.Icc z_cut hi) := by
    refine (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
    have h1 : ContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x) (D ×ˢ Set.Icc z_cut hi) :=
      hf1_cont.comp (continuousOn_fst.prodMk continuousOn_const)
        (fun q hq => ⟨hq.1, Set.Ioo_subset_Icc_self hx⟩)
    have h2 : ContinuousOn (fun q : ℝ × ℝ => f_1 q.1 q.2) (D ×ˢ Set.Icc z_cut hi) :=
      hf1_cont.mono (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc hz_cut_Ioo.1.le le_rfl))
    exact h1.sub h2
  obtain ⟨δ₁a, hδ₁a_pos, hδ₁a⟩ := Metric.uniformContinuousOn_iff.1 h_diff_uc (c₀ / 2) (by positivity)
  have hg'_uc : ContinuousWithinAt g' I y₀ := hg'_cont y₀ hy₀_Ioo
  obtain ⟨δ₁b, hδ₁b_pos, hδ₁b⟩ := Metric.tendsto_nhdsWithin_nhds.1 hg'_uc (c₀ / 4) (by positivity)
  set δ₁ : ℝ := min ((y₂ - y₀) / 2) (min (δ₁a / 2) (δ₁b / 2))
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith [hy₀_Ioo₁₂.2])
    (lt_min (half_pos hδ₁a_pos) (half_pos hδ₁b_pos))
  have h_y₀δ₁_hi : y₀ + δ₁ < y₂ := by
    have : δ₁ ≤ (y₂ - y₀) / 2 := min_le_left _ _
    linarith [hy₀_Ioo₁₂.2]
  have h_y₀δ₁_Ioo : Set.Icc y₀ (y₀ + δ₁) ⊆ I := fun u hu =>
    ⟨lt_of_lt_of_le hy₀_Ioo.1 hu.1, lt_of_le_of_lt (hu.2.trans h_y₀δ₁_hi.le) hy₂.2⟩
  set K_rect : Set (ℝ × ℝ) := Set.Icc y₀ (y₀ + δ₁) ×ˢ Set.Icc x z_cut
  have hK_rect_sub : K_rect ⊆ I ×ˢ I := Set.prod_mono h_y₀δ₁_Ioo
    (Set.Icc_subset_Ioo hx.1 hz_cut_hi)
  have hK_rect_compact : IsCompact K_rect := isCompact_Icc.prod isCompact_Icc
  have hK_rect_ne : K_rect.Nonempty :=
    ⟨(y₀, x), ⟨left_mem_Icc.2 (by linarith), left_mem_Icc.2 hz_cut_x.le⟩⟩
  have hneg_f12_K_cont : ContinuousOn (fun q : ℝ × ℝ => - f_12 q.1 q.2) K_rect :=
    (hf12_cont.mono (hK_rect_sub.trans (Set.prod_mono Set.Ioo_subset_Icc_self
      Set.Ioo_subset_Icc_self))).neg
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK_rect_compact.exists_isMinOn hK_rect_ne hneg_f12_K_cont
  set m₁₂ : ℝ := - f_12 p_min.1 p_min.2
  have hm₁₂_pos : 0 < m₁₂ := neg_pos.2 (hf12_neg p_min.1 (hK_rect_sub hp_min_mem).1
    p_min.2 (hK_rect_sub hp_min_mem).2)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.1
    (hK_rect_compact.uniformContinuousOn_of_continuous hneg_f12_K_cont) m₁₂ hm₁₂_pos
  have hsd_lim := tendsto_measureReal_symmDiff_matchingSection hf_cont hW_cont hy₀_D (hzero y₀ hy₀_Ioo)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsd_lim
    (p.r / (4 * p.kappa)) (div_pos p.hr (mul_pos (by norm_num) p.kappa_pos))
  set δ : ℝ := min δ₁ (min (δ₂ / 2) (δ₃ / 2))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min (half_pos hδ₂_pos) (half_pos hδ₃_pos))
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_lt₂ : δ < δ₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hδ₂_pos)
  have hδ_lt₃ : δ < δ₃ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self hδ₃_pos)
  have h_not_all_nonpos : ¬ ∀ s ∈ Set.Icc y₀ (y₀ + δ), g' s ≤ 0 := by
    intro h_le0
    have h_ant : surplus f W x (y₀ + δ) ≤ surplus f W x y₀ := by
      have h_sub_Ioo : Set.Icc y₀ (y₀ + δ) ⊆ I :=
        (Set.Icc_subset_Icc_right (by linarith)).trans h_y₀δ₁_Ioo
      have h_deriv_Ioo : DifferentiableOn ℝ (fun t => surplus f W x t)
          (interior (Set.Icc y₀ (y₀ + δ))) := fun t ht =>
        (hg'_deriv t (h_sub_Ioo (interior_subset ht))).differentiableAt.differentiableWithinAt
      have h_le_int : ∀ t ∈ interior (Set.Icc y₀ (y₀ + δ)),
          deriv (fun s => surplus f W x s) t ≤ 0 := fun t ht => by
        rw [(hg'_deriv t (h_sub_Ioo (interior_subset ht))).deriv]
        exact h_le0 t (interior_subset ht)
      have h_diff_le := (convex_Icc y₀ (y₀ + δ)).image_sub_le_mul_sub_of_deriv_le
        (hg_cont.mono (h_sub_Ioo.trans Set.Ioo_subset_Icc_self)) h_deriv_Ioo h_le_int
        y₀ (left_mem_Icc.2 (by linarith)) (y₀ + δ) (right_mem_Icc.2 (by linarith)) (by linarith)
      linarith
    exact (hm_lt_right _ ⟨by linarith, by linarith [h_y₀δ₁_hi, hδ_le₁]⟩).not_ge
      (hy₀_val ▸ h_ant)
  push Not at h_not_all_nonpos
  obtain ⟨s₁, hs₁_mem, hs₁_pos⟩ := h_not_all_nonpos
  have hs₁_sub_Ioo : Set.Icc y₀ s₁ ⊆ I :=
    (Set.Icc_subset_Icc_right hs₁_mem.2).trans
      ((Set.Icc_subset_Icc_right (by linarith)).trans h_y₀δ₁_Ioo)
  obtain ⟨s_star, hs_star_mem, hs_star_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨s₁, right_mem_Icc.2 hs₁_mem.1⟩ (hg'_cont.mono hs₁_sub_Ioo)
  have hs_star_pos : 0 < g' s_star := lt_of_lt_of_le hs₁_pos (hs_star_max (right_mem_Icc.2 hs₁_mem.1))
  set Z : Set ℝ := Set.Icc y₀ s_star ∩ g' ⁻¹' Set.Iic 0
  have hs_star_sub_Ioo : Set.Icc y₀ s_star ⊆ I :=
    (Set.Icc_subset_Icc_right hs_star_mem.2).trans hs₁_sub_Ioo
  have hZ_closed : IsClosed Z :=
    (hg'_cont.mono hs_star_sub_Ioo).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set y₀' : ℝ := sSup Z
  have hy₀'_Z : y₀' ∈ Z := hZ_closed.csSup_mem ⟨y₀, ⟨left_mem_Icc.2 hs_star_mem.1, by simp [hg'_y₀]⟩⟩
    ⟨s_star, fun _ h => h.1.2⟩
  have hy₀'_lt_s_star : y₀' < s_star := lt_of_le_of_ne hy₀'_Z.1.2 fun heq => by
    have h0 : g' y₀' ≤ 0 := hy₀'_Z.2
    rw [heq] at h0; exact hs_star_pos.not_ge h0
  have hg'_y₀' : g' y₀' = 0 := by
    refine le_antisymm hy₀'_Z.2 ?_
    by_contra! hneg
    obtain ⟨u, hu_mem, hu_zero⟩ := intermediate_value_Icc hy₀'_lt_s_star.le
      (hg'_cont.mono ((Set.Icc_subset_Icc_left hy₀'_Z.1.1).trans hs_star_sub_Ioo))
      ⟨hneg.le, hs_star_pos.le⟩
    have hu_le : u ≤ y₀' := le_csSup ⟨s_star, fun _ h => h.1.2⟩
      ⟨⟨hy₀'_Z.1.1.trans hu_mem.1, hu_mem.2⟩, hu_zero.le⟩
    have hu_ne : u ≠ y₀' := fun h => by rw [h] at hu_zero; exact hneg.ne hu_zero
    exact hu_ne (le_antisymm hu_le hu_mem.1)
  have hg'_nonneg_between : ∀ u ∈ Set.Icc y₀' s_star, 0 ≤ g' u := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h_lt
    · exact hg'_y₀'.ge
    · by_contra! hneg
      exact h_lt.not_ge (le_csSup ⟨s_star, fun _ h => h.1.2⟩
        ⟨⟨hy₀'_Z.1.1.trans hu.1, hu.2⟩, hneg.le⟩)
  have hy₀'_Ioo : y₀' ∈ I := hs_star_sub_Ioo hy₀'_Z.1
  have hs_star_Ioo : s_star ∈ I := hs₁_sub_Ioo hs_star_mem
  have hy₀'_δ : y₀' ∈ Set.Icc y₀ (y₀ + δ) :=
    ⟨hy₀'_Z.1.1, hy₀'_Z.1.2.trans (hs_star_mem.2.trans hs₁_mem.2)⟩
  have hs_star_δ : s_star ∈ Set.Icc y₀ (y₀ + δ) :=
    ⟨hs_star_mem.1, hs_star_mem.2.trans hs₁_mem.2⟩
  have hy₀'_s_sub_Ioo : Set.Icc y₀' s_star ⊆ I :=
    (Set.Icc_subset_Icc_left hy₀'_Z.1.1).trans hs_star_sub_Ioo
  set My₀ : Set ℝ := matchingSection (matchingSet f W) y₀ ∩ D
  set My₀' : Set ℝ := matchingSection (matchingSet f W) y₀' ∩ D
  set Ms : Set ℝ := matchingSection (matchingSet f W) s_star ∩ D
  set A' : Set ℝ := Ms \ My₀'
  set B' : Set ℝ := My₀' \ Ms
  have hMy₀'_meas : MeasurableSet My₀' := measurableSet_matchingSection_inter f W
    (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hy₀'_Ioo)) hW_cont
  have hMs_meas : MeasurableSet Ms := measurableSet_matchingSection_inter f W
    (continuousOn_uncurry_fst hf_cont (Set.Ioo_subset_Icc_self hs_star_Ioo)) hW_cont
  have hA'_meas : MeasurableSet A' := hMs_meas.diff hMy₀'_meas
  have hB'_meas : MeasurableSet B' := hMy₀'_meas.diff hMs_meas
  have h_term1 := term1_nonpos_of_lsub μ hf_cont hf1_cont hf12_cont hf1_deriv hf1_pos hf12_neg
    hf1_lsub hf12_lsub hW_cont hx hy₀'_Ioo hs_star_Ioo hy₀'_lt_s_star.le (by linarith [hg'_y₀'])
  have h_psi_int : IntegrableOn (fun z => f_1 s_star x - f_1 s_star z) D μ :=
    continuousOn_Icc_integrableOn
      ((continuousOn_const (c := f_1 s_star x)).sub
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hs_star_Ioo)))
  have h_decomp :
      ∫ z in Ms, (f_1 s_star x - f_1 s_star z) ∂μ =
        ∫ z in My₀', (f_1 s_star x - f_1 s_star z) ∂μ +
          ∫ z in A', (f_1 s_star x - f_1 s_star z) ∂μ -
          ∫ z in B', (f_1 s_star x - f_1 s_star z) ∂μ := by
    let ψ := fun z => f_1 s_star x - f_1 s_star z
    have h1 : ∫ z in Ms, ψ z ∂μ = ∫ z in D, Ms.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hMs_meas, Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    have h2 : ∫ z in My₀', ψ z ∂μ = ∫ z in D, My₀'.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hMy₀'_meas, Set.inter_eq_self_of_subset_right Set.inter_subset_right]
    have h3 : ∫ z in A', ψ z ∂μ = ∫ z in D, A'.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hA'_meas,
        Set.inter_eq_self_of_subset_right (Set.sdiff_subset.trans Set.inter_subset_right)]
    have h4 : ∫ z in B', ψ z ∂μ = ∫ z in D, B'.indicator ψ z ∂μ := by
      rw [setIntegral_indicator hB'_meas,
        Set.inter_eq_self_of_subset_right (Set.sdiff_subset.trans Set.inter_subset_right)]
    have h_pt : (fun z => Ms.indicator ψ z) =
        fun z => (My₀'.indicator ψ z + A'.indicator ψ z) - B'.indicator ψ z := by
      ext z
      by_cases hzs : z ∈ Ms <;> by_cases hzy : z ∈ My₀' <;>
        simp [Set.indicator, A', B', hzs, hzy]
    have hMy₀'_int : IntegrableOn (fun z => My₀'.indicator ψ z) D μ :=
      h_psi_int.indicator hMy₀'_meas
    have hA'_int_i : IntegrableOn (fun z => A'.indicator ψ z) D μ :=
      h_psi_int.indicator hA'_meas
    have hB'_int_i : IntegrableOn (fun z => B'.indicator ψ z) D μ :=
      h_psi_int.indicator hB'_meas
    have h_add_int : IntegrableOn (fun z => My₀'.indicator ψ z + A'.indicator ψ z) D μ :=
      hMy₀'_int.add hA'_int_i
    change ∫ z in Ms, ψ z ∂μ =
      ∫ z in My₀', ψ z ∂μ + ∫ z in A', ψ z ∂μ - ∫ z in B', ψ z ∂μ
    rw [h1, h2, h3, h4, h_pt, integral_sub h_add_int hB'_int_i,
      integral_add hMy₀'_int hA'_int_i]
  have h_B'_nonneg : 0 ≤ ∫ z in B', (f_1 s_star x - f_1 s_star z) ∂μ := by
    refine setIntegral_nonneg hB'_meas fun z hzB => ?_
    have hzD : z ∈ D := hzB.1.2
    have hxz : x < z := by
      by_contra! hzx
      have h_mon : surplus f W y₀' z ≤ surplus f W s_star z := by
        have hS_cont : ContinuousOn (fun u => surplus f W u z) (Set.Icc y₀' s_star) :=
          ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun u hu => ⟨Set.Ioo_subset_Icc_self (hy₀'_s_sub_Ioo hu), hzD⟩).sub
            (hW_cont.mono (hy₀'_s_sub_Ioo.trans Set.Ioo_subset_Icc_self))).sub
            (continuousOn_const (c := W z))
        have hS_deriv : DifferentiableOn ℝ (fun u => surplus f W u z)
            (interior (Set.Icc y₀' s_star)) := fun u hu =>
          (hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell
            (hy₀'_s_sub_Ioo (interior_subset hu)) hzD
            (hzero u (hy₀'_s_sub_Ioo (interior_subset hu)))).differentiableAt.differentiableWithinAt
        have hS_nonneg : ∀ u ∈ interior (Set.Icc y₀' s_star),
            0 ≤ deriv (fun s => surplus f W s z) u := fun u hu => by
          have hu_Icc : u ∈ Set.Icc y₀' s_star := interior_subset hu
          have hu_Ioo : u ∈ I := hy₀'_s_sub_Ioo hu_Icc
          rw [(hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell hu_Ioo hzD
            (hzero u hu_Ioo)).deriv]
          have h1 : 0 ≤ f_1 u z - f_1 u x := by
            have h_sub_neg := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hu_Ioo
              hzD (Set.Ioo_subset_Icc_self hx) hzx
            have h_le0 : f_1 u x - f_1 u z ≤ 0 := by
              rw [h_sub_neg, intervalIntegral.integral_of_le hzx]
              exact setIntegral_nonpos measurableSet_Ioc fun t ht =>
                hf12_nonpos_I_D u hu_Ioo t ⟨hzD.1.trans ht.1.le, ht.2.trans hx.2.le⟩
            linarith
          have h2 : 0 ≤ g' u := hg'_nonneg_between u hu_Icc
          dsimp [g'] at h2
          linarith
        have h_diff := (convex_Icc y₀' s_star).mul_sub_le_image_sub_of_le_deriv
          hS_cont hS_deriv hS_nonneg y₀' (left_mem_Icc.2 hy₀'_lt_s_star.le)
          s_star (right_mem_Icc.2 hy₀'_lt_s_star.le) hy₀'_lt_s_star.le
        linarith
      exact hzB.2 ⟨hzB.1.1.trans h_mon, hzD⟩
    have h_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo
      (Set.Ioo_subset_Icc_self hx) hzD hxz.le
    have h_le0 : f_1 s_star z - f_1 s_star x ≤ 0 := by
      rw [h_eq, intervalIntegral.integral_of_le hxz.le]
      exact setIntegral_nonpos measurableSet_Ioc fun t ht =>
        hf12_nonpos_I_D s_star hs_star_Ioo t ⟨hx.1.le.trans ht.1.le, ht.2.trans hzD.2⟩
    linarith [h_le0]
  have h_A'_bound : ∀ z ∈ A', f_1 s_star x - f_1 s_star z ≤ 2 * g' s_star := by
    intro z hzA
    have hzD : z ∈ D := hzA.1.2
    by_cases hzx : z ≤ x
    · have hle0 : f_1 s_star x - f_1 s_star z ≤ 0 := by
        have h_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo
          hzD (Set.Ioo_subset_Icc_self hx) hzx
        have h_pos : 0 ≤ - (f_1 s_star x - f_1 s_star z) := by
          rw [h_eq, intervalIntegral.integral_of_le hzx, ← integral_neg]
          exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
            neg_nonneg.2 (hf12_nonpos_I_D s_star hs_star_Ioo t ⟨hzD.1.trans ht.1.le, ht.2.trans hx.2.le⟩)
        linarith [h_pos]
      exact hle0.trans (by linarith [hs_star_pos])
    · push Not at hzx
      have hz_lt_cut : z < z_cut := by
        by_contra! hz_cut_le
        have hz_c : z ∈ Set.Icc z_cut hi := ⟨hz_cut_le, hzD.2⟩
        have h_decr : surplus f W s_star z ≤ surplus f W y₀' z := by
          have hS_cont : ContinuousOn (fun u => surplus f W u z) (Set.Icc y₀' s_star) :=
            ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun u hu => ⟨Set.Ioo_subset_Icc_self (hy₀'_s_sub_Ioo hu), hzD⟩).sub
              (hW_cont.mono (hy₀'_s_sub_Ioo.trans Set.Ioo_subset_Icc_self))).sub
              (continuousOn_const (c := W z))
          have hS_deriv : DifferentiableOn ℝ (fun u => surplus f W u z)
              (interior (Set.Icc y₀' s_star)) := fun u hu =>
            (hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell
              (hy₀'_s_sub_Ioo (interior_subset hu)) hzD
              (hzero u (hy₀'_s_sub_Ioo (interior_subset hu)))).differentiableAt.differentiableWithinAt
          have hS_nonpos : ∀ u ∈ interior (Set.Icc y₀' s_star),
              deriv (fun s => surplus f W s z) u ≤ 0 := fun u hu => by
            have hu_Icc : u ∈ Set.Icc y₀' s_star := interior_subset hu
            have hu_Ioo : u ∈ I := hy₀'_s_sub_Ioo hu_Icc
            have hu_δ : u ∈ Set.Icc y₀ (y₀ + δ) :=
              ⟨hy₀'_δ.1.trans hu_Icc.1, hu_Icc.2.trans hs_star_δ.2⟩
            have hu_dist1 : dist (u, z) (y₀, z) < δ₁a := by
              have h_le : dist (u, z) (y₀, z) = |u - y₀| := by
                rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
              rw [h_le, abs_of_nonneg (sub_nonneg.2 hu_δ.1)]
              have h_d : δ₁ ≤ δ₁a / 2 := (min_le_right _ _).trans (min_le_left _ _)
              linarith [hu_δ.2, hδ_le₁]
            have hu_dist2 : dist u y₀ < δ₁b := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu_δ.1)]
              have h_d : δ₁ ≤ δ₁b / 2 := (min_le_right _ _).trans (min_le_right _ _)
              linarith [hu_δ.2, hδ_le₁]
            have h_uc := hδ₁a (u, z) ⟨Set.Ioo_subset_Icc_self hu_Ioo, hz_c⟩
              (y₀, z) ⟨hy₀_D, hz_c⟩ hu_dist1
            have h_f1_zcut : f_1 y₀ z ≤ f_1 y₀ z_cut := by
              rw [← sub_nonpos,
                f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hy₀_Ioo
                  (Set.Ioo_subset_Icc_self hz_cut_Ioo) hzD hz_cut_le,
                intervalIntegral.integral_of_le hz_cut_le]
              exact setIntegral_nonpos measurableSet_Ioc fun t ht =>
                hf12_nonpos_I_D y₀ hy₀_Ioo t ⟨hz_cut_Ioo.1.le.trans ht.1.le, ht.2.trans hzD.2⟩
            have h_f1_u : f_1 u z - f_1 u x ≤ -(c₀ / 2) := by
              rw [Real.dist_eq] at h_uc
              linarith [(abs_lt.1 h_uc).1, h_f1_zcut]
            have h_g'_u : g' u < c₀ / 4 := by
              have hg_lt := hδ₁b hu_Ioo hu_dist2
              rw [hg'_y₀, Real.dist_eq, sub_zero] at hg_lt
              exact (abs_lt.1 hg_lt).2
            rw [(hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell hu_Ioo hzD
              (hzero u hu_Ioo)).deriv]
            dsimp [g'] at h_g'_u
            linarith
          have h_diff := (convex_Icc y₀' s_star).image_sub_le_mul_sub_of_deriv_le
            hS_cont hS_deriv hS_nonpos y₀' (left_mem_Icc.2 hy₀'_lt_s_star.le)
            s_star (right_mem_Icc.2 hy₀'_lt_s_star.le) hy₀'_lt_s_star.le
          linarith
        have h_neg_y : surplus f W y₀' z < 0 := by
          by_contra! h0; exact hzA.2 ⟨h0, hzD⟩
        exact ((h_decr.trans_lt h_neg_y).not_ge hzA.1.1).elim
      have hS_cont : ContinuousOn (fun u => surplus f W u z) (Set.Icc y₀' s_star) :=
        ((hf_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun u hu => ⟨Set.Ioo_subset_Icc_self (hy₀'_s_sub_Ioo hu), hzD⟩).sub
          (hW_cont.mono (hy₀'_s_sub_Ioo.trans Set.Ioo_subset_Icc_self))).sub
          (continuousOn_const (c := W z))
      have hS_deriv : ∀ u ∈ Set.Ioo y₀' s_star,
          HasDerivAt (fun s => surplus f W s z)
            (f_1 u z - bellmanDerivExpr p f f_1 μ W lo hi u) u := fun u hu =>
        hasDerivAt_surplus_fst hf_cont hf1_cont hf_deriv hW_cont hBell
          (hy₀'_s_sub_Ioo (Set.Ioo_subset_Icc_self hu)) hzD
          (hzero u (hy₀'_s_sub_Ioo (Set.Ioo_subset_Icc_self hu)))
      obtain ⟨u₀, hu₀_mem, hu₀_slope⟩ := exists_hasDerivAt_eq_slope (fun s => surplus f W s z)
        (fun u => f_1 u z - bellmanDerivExpr p f f_1 μ W lo hi u) hy₀'_lt_s_star hS_cont hS_deriv
      have hu₀_Ioo : u₀ ∈ I := hy₀'_s_sub_Ioo (Set.Ioo_subset_Icc_self hu₀_mem)
      have h_pos_diff : 0 < (surplus f W s_star z - surplus f W y₀' z) / (s_star - y₀') := by
        have h_neg_y : surplus f W y₀' z < 0 := by
          by_contra! h0; exact hzA.2 ⟨h0, hzD⟩
        have hz_s : 0 ≤ surplus f W s_star z := hzA.1.1
        exact div_pos (by linarith) (sub_pos.2 hy₀'_lt_s_star)
      have h_u₀_bound : f_1 u₀ x - f_1 u₀ z < g' s_star := by
        have h_lt : f_1 u₀ x - f_1 u₀ z < g' u₀ := by dsimp [g']; linarith [hu₀_slope, h_pos_diff]
        exact h_lt.trans_le (hs_star_max ⟨hy₀'_Z.1.1.trans hu₀_mem.1.le, hu₀_mem.2.le.trans hs_star_mem.2⟩)
      have hu₀_δ₁ : u₀ ∈ Set.Icc y₀ (y₀ + δ₁) :=
        ⟨hy₀'_δ.1.trans hu₀_mem.1.le, hu₀_mem.2.le.trans (hs_star_δ.2.trans (by linarith [hδ_le₁]))⟩
      have hs_star_δ₁ : s_star ∈ Set.Icc y₀ (y₀ + δ₁) :=
        ⟨hs_star_δ.1, hs_star_δ.2.trans (by linarith [hδ_le₁])⟩
      have h_int_cmp : ∫ t in x..z, (-f_12 s_star t) ≤ ∫ t in x..z, (2 * (-f_12 u₀ t)) := by
        rw [intervalIntegral.integral_of_le hzx.le, intervalIntegral.integral_of_le hzx.le]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht => ?_
        · exact (continuousOn_Icc_integrableOn
            ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hs_star_Ioo)).neg.mono
              (Set.Icc_subset_Icc hx.1.le (hz_lt_cut.le.trans hz_cut_hi.le)))).mono_set
            Set.Ioc_subset_Icc_self
        · exact ((continuousOn_Icc_integrableOn
            ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hu₀_Ioo)).neg.mono
              (Set.Icc_subset_Icc hx.1.le (hz_lt_cut.le.trans hz_cut_hi.le)))).mono_set
            Set.Ioc_subset_Icc_self).const_mul 2
        · have ht_rect : (u₀, t) ∈ K_rect :=
            ⟨hu₀_δ₁, ⟨ht.1.le, ht.2.trans hz_lt_cut.le⟩⟩
          have hs_rect : (s_star, t) ∈ K_rect :=
            ⟨hs_star_δ₁, ⟨ht.1.le, ht.2.trans hz_lt_cut.le⟩⟩
          have h_dist : dist (s_star, t) (u₀, t) < δ₂ := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
            have h_abs : |s_star - u₀| ≤ δ := by
              rw [abs_of_nonneg (sub_nonneg.2 hu₀_mem.2.le)]
              linarith [hs_star_δ.2, hy₀'_δ.1, hu₀_mem.1]
            exact h_abs.trans_lt hδ_lt₂
          have h_f12_diff := hδ₂ (s_star, t) hs_rect (u₀, t) ht_rect h_dist
          rw [Real.dist_eq] at h_f12_diff
          have h_min_le := hp_min ht_rect
          dsimp [m₁₂] at h_f12_diff h_min_le
          linarith [(abs_lt.1 h_f12_diff).2]
      have h_lhs_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo
        (Set.Ioo_subset_Icc_self hx) hzD hzx.le
      have h_rhs_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hu₀_Ioo
        (Set.Ioo_subset_Icc_self hx) hzD hzx.le
      rw [intervalIntegral.integral_neg, ← h_lhs_eq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_neg, ← h_rhs_eq] at h_int_cmp
      linarith
  have h_A'_int : ∫ z in A', (f_1 s_star x - f_1 s_star z) ∂μ ≤
      (2 * g' s_star) * μ.real A' := by
    have h_sub_Icc : A' ⊆ D := Set.sdiff_subset.trans Set.inter_subset_right
    have h_const_fin : μ A' ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono h_sub_Icc) measure_Icc_lt_top).ne
    have h_mono := setIntegral_mono_on (h_psi_int.mono_set h_sub_Icc)
      (integrableOn_const (C := 2 * g' s_star) (hs := h_const_fin)) hA'_meas h_A'_bound
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h_mono
  have h_A'_meas_lt : 2 * p.kappa * μ.real A' < p.r := by
    have hsd_tri : A' ⊆ symmDiff Ms My₀ ∪ symmDiff My₀ My₀' := fun z hz => by
      by_cases hzy : z ∈ My₀
      · exact Or.inr (Or.inl ⟨hzy, hz.2⟩)
      · exact Or.inl (Or.inl ⟨hz.1, hzy⟩)
    have h_sd_s : μ.real (symmDiff Ms My₀) < p.r / (4 * p.kappa) := by
      have h_dist : dist s_star y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs_star_δ.1)]
        linarith [hs_star_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hs_star_Ioo) h_dist
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)] at h_lt
      exact h_lt
    have h_sd_y : μ.real (symmDiff My₀ My₀') < p.r / (4 * p.kappa) := by
      have h_eq : symmDiff My₀ My₀' = symmDiff My₀' My₀ := symmDiff_comm _ _
      have h_dist : dist y₀' y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy₀'_δ.1)]
        linarith [hy₀'_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hy₀'_Ioo) h_dist
      rw [h_eq]
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (by unfold Measure.real; exact ENNReal.toReal_nonneg)] at h_lt
      exact h_lt
    have h_union_sub : symmDiff Ms My₀ ∪ symmDiff My₀ My₀' ⊆ D := by
      intro z hz
      rcases hz with (⟨hzs, _⟩ | ⟨hzy, _⟩) | (⟨hzy, _⟩ | ⟨hzy', _⟩)
      · exact hzs.2
      · exact hzy.2
      · exact hzy.2
      · exact hzy'.2
    have h_union_fin : μ (symmDiff Ms My₀ ∪ symmDiff My₀ My₀') ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono h_union_sub) measure_Icc_lt_top).ne
    have h_sub_real : μ.real A' ≤ μ.real (symmDiff Ms My₀) + μ.real (symmDiff My₀ My₀') :=
      (measureReal_mono hsd_tri h_union_fin).trans (measureReal_union_le _ _)
    have h_sum_lt : μ.real A' < p.r / (2 * p.kappa) := by
      have hk : 0 < p.kappa := p.kappa_pos
      have : p.r / (4 * p.kappa) + p.r / (4 * p.kappa) = p.r / (2 * p.kappa) := by
        field_simp [hk.ne']; ring
      linarith
    have h_mul : μ.real A' * (2 * p.kappa) < p.r :=
      (lt_div_iff₀ (mul_pos (by norm_num) p.kappa_pos)).1 h_sum_lt
    linarith
  have h_main_eq : (p.r + p.kappa * μ.real Ms) * g' s_star =
      p.r * f_1 s_star x + p.kappa * ∫ z in Ms, (f_1 s_star x - f_1 s_star z) ∂μ := by
    unfold g' bellmanDerivExpr
    have hden_pos : 0 < p.r + p.kappa * μ.real Ms := bellmanDerivExpr_denom_pos p μ Ms
    have hf1_int : IntegrableOn (fun z => f_1 s_star z) Ms μ :=
      (continuousOn_Icc_integrableOn
        (continuousOn_uncurry_fst hf1_cont (Set.Ioo_subset_Icc_self hs_star_Ioo))).mono_set
        Set.inter_subset_right
    have hc_int : IntegrableOn (fun _ : ℝ => f_1 s_star x) Ms μ :=
      integrableOn_const (C := f_1 s_star x)
        (hs := (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne)
    rw [mul_sub, mul_div_cancel₀ _ hden_pos.ne', integral_sub hc_int hf1_int,
      setIntegral_const, smul_eq_mul]
    ring
  have h_neg_term1 : p.r * f_1 s_star x + p.kappa * ∫ z in My₀', (f_1 s_star x - f_1 s_star z) ∂μ ≤ 0 := by
    have h_neg_int : ∫ z in My₀', (f_1 s_star x - f_1 s_star z) ∂μ =
        - ∫ z in My₀', (f_1 s_star z - f_1 s_star x) ∂μ := by
      rw [← integral_neg]; congr 1; ext z; ring
    rw [h_neg_int]; linarith
  have h_final : (p.r + p.kappa * μ.real Ms) * g' s_star ≤ (2 * p.kappa * μ.real A') * g' s_star := by
    rw [h_main_eq, h_decomp]
    have hk := p.kappa_pos.le
    nlinarith [mul_le_mul_of_nonneg_left h_A'_int hk, mul_le_mul_of_nonneg_left h_B'_nonneg hk]
  have h_div := le_of_mul_le_mul_right h_final hs_star_pos
  have hm_nonneg : 0 ≤ p.kappa * μ.real Ms := mul_nonneg p.kappa_pos.le ENNReal.toReal_nonneg
  linarith

/-- **Shimer & Smith (2000), Theorem 1 (NAM Dual: Convex Matching Sections)**:
Under submodularity and log-submodularity of `(f_1, -f_{12})`, matching sections on `[lo, hi]`
are convex. -/
theorem convexSections_of_logSubmodular {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ}
    {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hlo : lo ≤ hi)
    (hf_sym : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y = f y x)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi, HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_neg : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, f_12 u t < 0)
    (hf1_lsub : LogSubmodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lsub : LogSubmodularOn (fun u t => - f_12 u t) (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hzero : ∀ u ∈ Set.Ioo lo hi, μ {z ∈ Set.Icc lo hi | surplus f W u z = 0} = 0) :
    HasConvexSectionsOn (matchingSet f W) (Set.Icc lo hi) (Set.Icc lo hi) := by
  have hqc := surplus_quasiconcave_of_logSubmodular hlo hf_sym hf_cont hf1_cont hf12_cont
    hf_deriv hf1_deriv hf1_pos hf12_neg hf1_lsub hf12_lsub hW_cont hBell hzero
  intro x hx
  rw [Set.ordConnected_iff]
  rintro y₁ ⟨hy₁M, hy₁D⟩ y₂ ⟨hy₂M, hy₂D⟩ hy₁₂ z hz
  have h1 : 0 ≤ surplus f W x y₁ := hy₁M
  have h2 : 0 ≤ surplus f W x y₂ := hy₂M
  refine ⟨?_, Set.Icc_subset_Icc hy₁D.1 hy₂D.2 hz⟩
  exact (le_min h1 h2).trans (hqc x hx y₁ hy₁D y₂ hy₂D z hz)

/-!
## 6. Theorem 2: Sufficient Conditions for PAM and NAM

When `f`, `f₁`, and `f₁₂` are positive and log-supermodular on `(lo, hi)`, Proposition 2 +
Theorem 1 (`convexSections_of_logSupermodular`) combine with a diagonal self-matching argument
(`equilibrium_hasDiagonal_of_logSupermodular`) to show that any continuous Bellman solution
induces a lattice-PAM matching set with monotone matching boundaries `a ≤ b`
(`pam_of_logSupermodular`).

Analogously, under log-submodularity (`0 < f`, `0 < f₁`, `f₁₂ < 0`, with `f₁` and `-f₁₂`
log-submodular on `(lo, hi)`), convex matching sections (`convexSections_of_logSubmodular`)
plus a direct Bellman upper-bound argument give antitone lower and upper matching boundaries
and `IsAntiLatticeNAMOn` (`nam_of_logSubmodular`).
-/

private lemma logSupermodularOn_Icc_of_Ioo
    {g : ℝ → ℝ → ℝ} {lo hi : ℝ} (hlo : lo ≤ hi)
    (hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hg_nonneg : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, 0 ≤ g x y)
    (hg_lspm : LogSupermodularOn g (Set.Ioo lo hi) (Set.Ioo lo hi)) :
    LogSupermodularOn g (Set.Icc lo hi) (Set.Icc lo hi) := by
  refine ⟨hg_nonneg, ?_⟩
  rcases eq_or_lt_of_le hlo with rfl | hlo_lt
  · intro x₁ x₂ hx₁ hx₂ _ y₁ y₂ hy₁ hy₂ _
    have hx₁e : x₁ = lo := le_antisymm hx₁.2 hx₁.1
    have hx₂e : x₂ = lo := le_antisymm hx₂.2 hx₂.1
    have hy₁e : y₁ = lo := le_antisymm hy₁.2 hy₁.1
    have hy₂e : y₂ = lo := le_antisymm hy₂.2 hy₂.1
    subst hx₁e; subst hx₂e; subst hy₁e; subst hy₂e
    exact le_rfl
  · let ε : ℕ → ℝ := fun n => (hi - lo) / ((n : ℝ) + 3)
    let clamp : ℝ → ℕ → ℝ := fun t n => max (lo + ε n) (min (hi - ε n) t)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n =>
      div_pos (sub_pos.2 hlo_lt) (by positivity)
    have hε_lt : ∀ n : ℕ, ε n < (hi - lo) / 2 := fun n => by
      dsimp [ε]
      exact div_lt_div_of_pos_left (sub_pos.2 hlo_lt) (by positivity) (by linarith)
    have hclamp_Ioo : ∀ t (n : ℕ), clamp t n ∈ Set.Ioo lo hi := fun t n => by
      have h1 : 0 < ε n := hε_pos n
      have h2 : ε n < (hi - lo) / 2 := hε_lt n
      have h_lo_hi : lo + ε n < hi - ε n := by linarith
      refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      exact max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hclamp_mono : ∀ {t₁ t₂ : ℝ} (n : ℕ), t₁ ≤ t₂ → clamp t₁ n ≤ clamp t₂ n :=
      fun n h => max_le_max_left _ (min_le_min_left _ h)
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop
        (Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop) (hi - lo)
    have hclamp_lim : ∀ t ∈ Set.Icc lo hi, Tendsto (fun n => clamp t n) atTop (𝓝 t) := by
      intro t ht
      have h_lo_lim : Tendsto (fun n => lo + ε n) atTop (𝓝 lo) := by
        simpa using tendsto_const_nhds.add hε_lim
      have h_hi_lim : Tendsto (fun n => hi - ε n) atTop (𝓝 hi) := by
        simpa using tendsto_const_nhds.sub hε_lim
      have h_lim := h_lo_lim.max (h_hi_lim.min (tendsto_const_nhds (x := t)))
      simpa [clamp, min_eq_right ht.2, max_eq_right ht.1] using h_lim
    have hg_lim : ∀ u ∈ Set.Icc lo hi, ∀ v ∈ Set.Icc lo hi,
        Tendsto (fun n => g (clamp u n) (clamp v n)) atTop (𝓝 (g u v)) := by
      intro u hu v hv
      have h_uv : Tendsto (fun n => (clamp u n, clamp v n)) atTop (𝓝 (u, v)) :=
        (hclamp_lim u hu).prodMk_nhds (hclamp_lim v hv)
      have h_cont_at : ContinuousWithinAt (Function.uncurry g)
          (Set.Icc lo hi ×ˢ Set.Icc lo hi) (u, v) := hg_cont (u, v) ⟨hu, hv⟩
      change Tendsto (Function.uncurry g ∘ fun n => (clamp u n, clamp v n)) atTop
        (𝓝 (Function.uncurry g (u, v)))
      refine h_cont_at.tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h_uv, Eventually.of_forall fun n =>
        ⟨Set.Ioo_subset_Icc_self (hclamp_Ioo u n), Set.Ioo_subset_Icc_self (hclamp_Ioo v n)⟩⟩
    intro x₁ x₂ hx₁ hx₂ hx₁₂ y₁ y₂ hy₁ hy₂ hy₁₂
    have h_lhs : Tendsto (fun n => g (clamp x₁ n) (clamp y₂ n) * g (clamp x₂ n) (clamp y₁ n))
        atTop (𝓝 (g x₁ y₂ * g x₂ y₁)) :=
      (hg_lim x₁ hx₁ y₂ hy₂).mul (hg_lim x₂ hx₂ y₁ hy₁)
    have h_rhs : Tendsto (fun n => g (clamp x₁ n) (clamp y₁ n) * g (clamp x₂ n) (clamp y₂ n))
        atTop (𝓝 (g x₁ y₁ * g x₂ y₂)) :=
      (hg_lim x₁ hx₁ y₁ hy₁).mul (hg_lim x₂ hx₂ y₂ hy₂)
    exact le_of_tendsto_of_tendsto' h_lhs h_rhs fun n =>
      hg_lspm.2 (hclamp_Ioo x₁ n) (hclamp_Ioo x₂ n) (hclamp_mono n hx₁₂)
        (hclamp_Ioo y₁ n) (hclamp_Ioo y₂ n) (hclamp_mono n hy₁₂)

private lemma hasIncreasingDifferencesOn_Icc_of_deriv_nonneg
    {f f_1 f_12 : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi,
      HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf12_nonneg : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 ≤ f_12 u t) :
    HasIncreasingDifferencesOn f (Set.Icc lo hi) (Set.Icc lo hi) := by
  intro x₁ x₂ hx₁ hx₂ hx₁₂ y₁ y₂ hy₁ hy₂ hy₁₂
  let D := Set.Icc lo hi
  let I := Set.Ioo lo hi
  have hf1_snd_mono : ∀ t ∈ I, MonotoneOn (fun y => f_1 t y) D := by
    intro t ht
    refine monotoneOn_of_deriv_nonneg (convex_Icc lo hi) ?_ ?_ ?_
    · exact hf1_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => ⟨Set.Ioo_subset_Icc_self ht, hy⟩
    · intro u hu
      rw [interior_Icc] at hu
      exact (hf1_deriv u hu t ht).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hf1_deriv u hu t ht).deriv]
      exact hf12_nonneg t ht u hu
  let φ : ℝ → ℝ := fun x => f x y₂ - f x y₁
  have hφ_mono : MonotoneOn φ D := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc lo hi) ?_ ?_ ?_
    · exact (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy₂⟩).sub
        (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy₁⟩)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hf_deriv t ht y₂ hy₂).sub (hf_deriv t ht y₁ hy₁)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hφ_d : HasDerivAt φ (f_1 t y₂ - f_1 t y₁) t :=
        (hf_deriv t ht y₂ hy₂).sub (hf_deriv t ht y₁ hy₁)
      rw [hφ_d.deriv]
      exact sub_nonneg.2 ((hf1_snd_mono t ht) hy₁ hy₂ hy₁₂)
  have h_le : φ x₁ ≤ φ x₂ := hφ_mono hx₁ hx₂ hx₁₂
  dsimp [φ] at h_le
  linarith

private lemma antitoneOn_f1_snd
    {f_1 f_12 : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf12_nonpos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, f_12 u t ≤ 0) :
    ∀ t ∈ Set.Ioo lo hi, AntitoneOn (fun y => f_1 t y) (Set.Icc lo hi) := by
  intro t ht
  refine antitoneOn_of_deriv_nonpos (convex_Icc lo hi) ?_ ?_ ?_
  · exact hf1_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => ⟨Set.Ioo_subset_Icc_self ht, hy⟩
  · intro u hu
    rw [interior_Icc] at hu
    exact (hf1_deriv u hu t ht).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    rw [(hf1_deriv u hu t ht).deriv]
    exact hf12_nonpos t ht u hu

private lemma hasDecreasingDifferencesOn_Icc_of_deriv_nonpos
    {f f_1 f_12 : ℝ → ℝ → ℝ} {lo hi : ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi,
      HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf12_nonpos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, f_12 u t ≤ 0) :
    ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ Set.Icc lo hi → x₂ ∈ Set.Icc lo hi → x₁ ≤ x₂ →
      ∀ ⦃y₁ y₂ : ℝ⦄, y₁ ∈ Set.Icc lo hi → y₂ ∈ Set.Icc lo hi → y₁ ≤ y₂ →
        f x₂ y₂ - f x₁ y₂ ≤ f x₂ y₁ - f x₁ y₁ := by
  intro x₁ x₂ hx₁ hx₂ hx₁₂ y₁ y₂ hy₁ hy₂ hy₁₂
  let D := Set.Icc lo hi
  have hf1_ant := antitoneOn_f1_snd hf1_cont hf1_deriv hf12_nonpos
  let φ : ℝ → ℝ := fun x => f x y₂ - f x y₁
  have hφ_ant : AntitoneOn φ D := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc lo hi) ?_ ?_ ?_
    · exact (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy₂⟩).sub
        (hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy₁⟩)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hf_deriv t ht y₂ hy₂).sub (hf_deriv t ht y₁ hy₁)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hφ_d : HasDerivAt φ (f_1 t y₂ - f_1 t y₁) t :=
        (hf_deriv t ht y₂ hy₂).sub (hf_deriv t ht y₁ hy₁)
      rw [hφ_d.deriv]
      exact sub_nonpos.2 ((hf1_ant t ht) hy₁ hy₂ hy₁₂)
  have h_le : φ x₂ ≤ φ x₁ := hφ_ant hx₁ hx₂ hx₁₂
  dsimp [φ] at h_le
  linarith

private lemma continuousOn_setIntegral_Icc
    {f : ℝ → ℝ → ℝ} {μ : Measure ℝ} {lo hi : ℝ} {M₀ : Set ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hM₀_sub : M₀ ⊆ Set.Icc lo hi) (hM₀_meas : MeasurableSet M₀) :
    ContinuousOn (fun z => ∫ y in M₀, f z y ∂μ) (Set.Icc lo hi) := by
  let D := Set.Icc lo hi
  have h_uc : UniformContinuousOn (Function.uncurry f) (D ×ˢ D) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf_cont
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  set m_den : ℝ := μ.real M₀ + 1
  have hm_den_pos : 0 < m_den := by
    have h0 : 0 ≤ μ.real M₀ := by unfold Measure.real; exact ENNReal.toReal_nonneg
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 h_uc (ε / m_den)
    (div_pos hε hm_den_pos)
  refine ⟨δ, hδ_pos, fun z hz h_dist => ?_⟩
  have h_int_z : IntegrableOn (fun y => f z y) M₀ μ :=
    (continuousOn_Icc_integrableOn (hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => ⟨hz, hy⟩)).mono_set hM₀_sub
  have h_int_z₀ : IntegrableOn (fun y => f z₀ y) M₀ μ :=
    (continuousOn_Icc_integrableOn (hf_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => ⟨hz₀, hy⟩)).mono_set hM₀_sub
  have hM₀_fin : μ M₀ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hM₀_sub) measure_Icc_lt_top).ne
  have h_pt : ∀ y ∈ M₀, ‖f z y - f z₀ y‖ ≤ ε / m_den := fun y hy => by
    have h_pair_dist : dist (z, y) (z₀, y) < δ := by
      simpa [Prod.dist_eq, dist_self] using h_dist
    have h_lt := hδ (z, y) ⟨hz, hM₀_sub hy⟩ (z₀, y) ⟨hz₀, hM₀_sub hy⟩ h_pair_dist
    rw [Real.dist_eq] at h_lt
    exact le_of_lt h_lt
  rw [Real.dist_eq, ← integral_sub h_int_z h_int_z₀]
  have h_abs_le : |∫ y in M₀, (f z y - f z₀ y) ∂μ| ≤
      ∫ y in M₀, ‖f z y - f z₀ y‖ ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => f z y - f z₀ y)
  have h_bound : ∫ y in M₀, ‖f z y - f z₀ y‖ ∂μ ≤ (ε / m_den) * μ.real M₀ := by
    have h_mono := setIntegral_mono_on (h_int_z.sub h_int_z₀).norm
      (integrableOn_const (C := ε / m_den) (hs := hM₀_fin)) hM₀_meas h_pt
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h_mono
  have h_final : (ε / m_den) * μ.real M₀ < ε := by
    calc (ε / m_den) * μ.real M₀ < (ε / m_den) * m_den :=
          mul_lt_mul_of_pos_left (by dsimp [m_den]; linarith) (div_pos hε hm_den_pos)
        _ = ε := div_mul_cancel₀ ε hm_den_pos.ne'
  exact lt_of_le_of_lt (h_abs_le.trans h_bound) h_final

/-- **Diagonal self-matching under log-supermodularity.**
If `f` is symmetric, strictly positive, has increasing differences on `D = [lo, hi]`,
and is log-supermodular on `D`, and `W` is a continuous Bellman solution whose matching
sections are convex (`OrdConnected`), then every type `x ∈ D` finds itself acceptable:
`HasDiagonalOn (matchingSet f W) D`. -/
theorem equilibrium_hasDiagonal_of_logSupermodular
    {p : SearchParams} {f : ℝ → ℝ → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hf_sym : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y = f y x)
    (hf_pos : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, 0 < f x y)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_inc : HasIncreasingDifferencesOn f (Set.Icc lo hi) (Set.Icc lo hi))
    (hf_lspm : LogSupermodularOn f (Set.Icc lo hi) (Set.Icc lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hConv : HasConvexSectionsOn (matchingSet f W) (Set.Icc lo hi) (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W) :
    HasDiagonalOn (matchingSet f W) (Set.Icc lo hi) := by
  let D : Set ℝ := Set.Icc lo hi
  intro x hx
  by_contra h_diag
  have hS_xx_neg : surplus f W x x < 0 := lt_of_not_ge h_diag
  have hf_xx_pos : 0 < f x x := hf_pos x hx x hx
  have hWx_pos : 0 < W x := by
    have : f x x - W x - W x < 0 := hS_xx_neg
    linarith
  let M₀ : Set ℝ := matchingSection (matchingSet f W) x ∩ D
  have hM₀_meas : MeasurableSet M₀ :=
    measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx) hW_cont
  have hx_bell : p.r * W x = p.kappa * ∫ y in M₀, surplus f W x y ∂μ := hBell x hx
  have h_int_pos : 0 < ∫ y in M₀, surplus f W x y ∂μ := by
    have h_lhs : 0 < p.r * W x := mul_pos p.hr hWx_pos
    rw [hx_bell] at h_lhs
    exact (mul_pos_iff.1 h_lhs).elim (fun h => h.2) (fun h => (p.kappa_pos.not_ge h.1.le).elim)
  have hm_pos : 0 < μ.real M₀ := by
    by_contra hm_le
    have hm_nonneg : 0 ≤ μ.real M₀ := by unfold Measure.real; exact ENNReal.toReal_nonneg
    have hm_zero : μ.real M₀ = 0 := le_antisymm (not_lt.1 hm_le) hm_nonneg
    have hM₀_fin : μ M₀ ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
    have hμM₀_zero : μ M₀ = 0 := by
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left hM₀_fin] at hm_zero
    have h_zero : ∫ y in M₀, surplus f W x y ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.2 hμM₀_zero, integral_zero_measure]
    linarith
  have hM₀_sub_Mz : ∀ z ∈ M₀, M₀ ⊆ matchingSection (matchingSet f W) z ∩ D := by
    have hz_self : ∀ z ∈ M₀, z ∈ matchingSection (matchingSet f W) z ∩ D := by
      intro z hz
      have hzD : z ∈ D := hz.2
      have h_inc_le : 2 * f x z ≤ f x x + f z z := by
        rcases le_total x z with hxz | hzx
        · have h1 := hf_inc hx hzD hxz hx hzD hxz
          rw [hf_sym z hzD x hx] at h1
          linarith
        · have h1 := hf_inc hzD hx hzx hzD hx hzx
          rw [hf_sym z hzD x hx] at h1
          linarith
      have h_xz_S : W x + W z ≤ f x z := by
        have : 0 ≤ surplus f W x z := hz.1
        linarith [show surplus f W x z = f x z - W x - W z from rfl]
      have h_zz_pos : 0 < surplus f W z z := by
        have : f x x < 2 * W x := by
          have : f x x - W x - W x < 0 := hS_xx_neg
          linarith
        change 0 < f z z - W z - W z
        linarith
      exact ⟨h_zz_pos.le, hzD⟩
    intro z hz y hy
    have hzD : z ∈ D := hz.2
    have hyD : y ∈ D := hy.2
    have hx_not : x ∉ M₀ := fun hxM => hS_xx_neg.not_ge hxM.1
    have h_same_side : (x < y ∧ x < z) ∨ (y < x ∧ z < x) := by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · rcases lt_trichotomy x z with hxz | rfl | hzx
        · exact Or.inl ⟨hxy, hxz⟩
        · exact (hx_not hz).elim
        · exact (hx_not ((hConv x hx).out hz hy ⟨hzx.le, hxy.le⟩)).elim
      · exact (hx_not hy).elim
      · rcases lt_trichotomy x z with hxz | rfl | hzx
        · exact (hx_not ((hConv x hx).out hy hz ⟨hyx.le, hxz.le⟩)).elim
        · exact (hx_not hz).elim
        · exact Or.inr ⟨hyx, hzx⟩
    have hx_in_Mz : x ∈ matchingSection (matchingSet f W) z ∩ D := by
      refine ⟨?_, hx⟩
      have : surplus f W z x = surplus f W x z := by
        simp only [surplus, hf_sym z hzD x hx]; ring
      change 0 ≤ surplus f W z x
      rw [this]; exact hz.1
    have hx_in_My : x ∈ matchingSection (matchingSet f W) y ∩ D := by
      refine ⟨?_, hx⟩
      have : surplus f W y x = surplus f W x y := by
        simp only [surplus, hf_sym y hyD x hx]; ring
      change 0 ≤ surplus f W y x
      rw [this]; exact hy.1
    rcases h_same_side with ⟨hxy, hxz⟩ | ⟨hyx, hzx⟩
    · rcases le_total y z with hyz | hzy
      · exact (hConv z hzD).out hx_in_Mz (hz_self z hz) ⟨hxy.le, hyz⟩
      · have hzyM := (hConv y hyD).out hx_in_My (hz_self y hy) ⟨hxz.le, hzy⟩
        refine ⟨?_, hyD⟩
        have : surplus f W z y = surplus f W y z := by
          simp only [surplus, hf_sym z hzD y hyD]; ring
        change 0 ≤ surplus f W z y
        rw [this]; exact hzyM.1
    · rcases le_total z y with hzy | hyz
      · exact (hConv z hzD).out (hz_self z hz) hx_in_Mz ⟨hzy, hyx.le⟩
      · have hyzM := (hConv y hyD).out (hz_self y hy) hx_in_My ⟨hyz, hzx.le⟩
        refine ⟨?_, hyD⟩
        have : surplus f W z y = surplus f W y z := by
          simp only [surplus, hf_sym z hzD y hyD]; ring
        change 0 ≤ surplus f W z y
        rw [this]; exact hyzM.1
  let m : ℝ := μ.real M₀
  let I_W : ℝ := ∫ y in M₀, W y ∂μ
  let I_x : ℝ := ∫ y in M₀, f x y ∂μ
  let I_00 : ℝ := ∫ z in M₀, ∫ y in M₀, f z y ∂μ ∂μ
  have hM₀_fin : μ M₀ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
  have hW_int : IntegrableOn W M₀ μ :=
    (continuousOn_Icc_integrableOn hW_cont).mono_set Set.inter_subset_right
  have hcW_int : IntegrableOn (fun _ => W x) M₀ μ :=
    integrableOn_const (C := W x) (hs := hM₀_fin)
  have hf_int : ∀ z ∈ D, IntegrableOn (fun y => f z y) M₀ μ := fun z hz =>
    (continuousOn_Icc_integrableOn (continuousOn_uncurry_fst hf_cont hz)).mono_set
      Set.inter_subset_right
  have h_eq_x : (p.r + p.kappa * m) * W x + p.kappa * I_W = p.kappa * I_x := by
    have h_surp : ∫ y in M₀, surplus f W x y ∂μ = I_x - m * W x - I_W := by
      have h_rw : (fun y => surplus f W x y) = fun y => (f x y - W x) - W y := by
        ext y; simp only [surplus]
      have h_sub1 : IntegrableOn (fun y => f x y - W x) M₀ μ := (hf_int x hx).sub hcW_int
      rw [h_rw, integral_sub h_sub1 hW_int,
        integral_sub (hf_int x hx) hcW_int, setIntegral_const, smul_eq_mul]
    rw [h_surp] at hx_bell
    linarith
  have h_bound_z : ∀ z ∈ M₀, p.kappa * ∫ y in M₀, f z y ∂μ ≤
      (p.r + p.kappa * m) * W z + p.kappa * I_W := by
    intro z hz
    have hzD : z ∈ D := hz.2
    let Mz := matchingSection (matchingSet f W) z ∩ D
    have hMz_meas : MeasurableSet Mz :=
      measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hzD) hW_cont
    have hMz_surp_int : IntegrableOn (fun y => surplus f W z y) Mz μ :=
      ((continuousOn_Icc_integrableOn
        (((continuousOn_uncurry_fst hf_cont hzD).sub continuousOn_const).sub hW_cont)).mono_set
        Set.inter_subset_right)
    have hMz_nonneg : 0 ≤ᵐ[μ.restrict Mz] fun y => surplus f W z y := by
      change ∀ᵐ y ∂(μ.restrict Mz), 0 ≤ surplus f W z y
      rw [ae_restrict_iff' hMz_meas]
      exact Eventually.of_forall fun y hy => hy.1
    have h_mono := setIntegral_mono_set hMz_surp_int hMz_nonneg
      (Eventually.of_forall fun y hy => hM₀_sub_Mz z hz hy)
    have hz_bell : p.r * W z = p.kappa * ∫ y in Mz, surplus f W z y ∂μ := hBell z hzD
    have h_surp_z : ∫ y in M₀, surplus f W z y ∂μ =
        (∫ y in M₀, f z y ∂μ) - m * W z - I_W := by
      have hcWz_int : IntegrableOn (fun _ => W z) M₀ μ :=
        integrableOn_const (C := W z) (hs := hM₀_fin)
      have h_rw : (fun y => surplus f W z y) = fun y => (f z y - W z) - W y := by
        ext y; simp only [surplus]
      have h_sub1 : IntegrableOn (fun y => f z y - W z) M₀ μ := (hf_int z hzD).sub hcWz_int
      rw [h_rw, integral_sub h_sub1 hW_int,
        integral_sub (hf_int z hzD) hcWz_int, setIntegral_const, smul_eq_mul]
    nlinarith [p.kappa_pos, h_mono, hz_bell, h_surp_z]
  have hF_cont : ContinuousOn (fun z => ∫ y in M₀, f z y ∂μ) D :=
    continuousOn_setIntegral_Icc hf_cont Set.inter_subset_right hM₀_meas
  have hF_int : IntegrableOn (fun z => ∫ y in M₀, f z y ∂μ) M₀ μ :=
    (continuousOn_Icc_integrableOn hF_cont).mono_set Set.inter_subset_right
  have h_bound_int : p.kappa * I_00 ≤ (p.r + 2 * (p.kappa * m)) * I_W := by
    have h_rhs_int : IntegrableOn (fun z => (p.r + p.kappa * m) * W z + p.kappa * I_W) M₀ μ :=
      (hW_int.const_mul (p.r + p.kappa * m)).add
        (integrableOn_const (C := p.kappa * I_W) (hs := hM₀_fin))
    have h_mono := setIntegral_mono_on (hF_int.const_mul p.kappa) h_rhs_int hM₀_meas h_bound_z
    rw [integral_const_mul, integral_add (hW_int.const_mul _)
      (integrableOn_const (C := p.kappa * I_W) (hs := hM₀_fin)),
      integral_const_mul, setIntegral_const, smul_eq_mul] at h_mono
    dsimp [I_00, I_W, m] at *
    linarith
  have h_pt_lspm : ∀ z ∈ M₀, ∀ y ∈ M₀, f x z * f x y ≤ f x x * f z y := by
    intro z hz y hy
    have hzD : z ∈ D := hz.2
    have hyD : y ∈ D := hy.2
    have hx_not : x ∉ M₀ := fun hxM => hS_xx_neg.not_ge hxM.1
    rcases lt_trichotomy x z with hxz | rfl | hzx
    · have hxy : x < y := by
        by_contra! hyx
        rcases eq_or_lt_of_le hyx with rfl | hyx_lt
        · exact hx_not hy
        · exact hx_not ((hConv x hx).out hy hz ⟨hyx_lt.le, hxz.le⟩)
      have h_ineq := hf_lspm.2 hx hzD hxz.le hx hyD hxy.le
      rwa [hf_sym z hzD x hx, mul_comm (f x y)] at h_ineq
    · exact (hx_not hz).elim
    · have hyx : y < x := by
        by_contra! hxy
        rcases eq_or_lt_of_le hxy with rfl | hxy_lt
        · exact hx_not hy
        · exact hx_not ((hConv x hx).out hz hy ⟨hzx.le, hxy_lt.le⟩)
      have h_ineq := hf_lspm.2 hzD hx hzx.le hyD hx hyx.le
      rw [hf_sym z hzD x hx, mul_comm (f z y)] at h_ineq
      exact h_ineq
  have h_Ix_sq : I_x * I_x ≤ f x x * I_00 := by
    have h_step1 : ∀ z ∈ M₀, f x z * I_x ≤ f x x * ∫ y in M₀, f z y ∂μ := by
      intro z hz
      have h_mono := setIntegral_mono_on ((hf_int x hx).const_mul (f x z))
        ((hf_int z hz.2).const_mul (f x x)) hM₀_meas (fun y hy => h_pt_lspm z hz y hy)
      rwa [integral_const_mul, integral_const_mul] at h_mono
    have h_mono2 := setIntegral_mono_on ((hf_int x hx).mul_const I_x)
      (hF_int.const_mul (f x x)) hM₀_meas h_step1
    rwa [integral_mul_const, integral_const_mul] at h_mono2
  set k : ℝ := p.kappa * m
  have hk_pos : 0 < k := mul_pos p.kappa_pos hm_pos
  have h2W : f x x < 2 * W x := by
    have : f x x - W x - W x < 0 := hS_xx_neg
    linarith
  have h_quad : (2 * p.kappa * I_x - f x x * (p.r + 2 * k)) ^ 2 +
      f x x ^ 2 * (p.r + 2 * k) * p.r > 0 := by
    have h1 : 0 ≤ (2 * p.kappa * I_x - f x x * (p.r + 2 * k)) ^ 2 := sq_nonneg _
    have h2 : 0 < f x x ^ 2 * (p.r + 2 * k) * p.r :=
      mul_pos (mul_pos (sq_pos_of_pos hf_xx_pos) (by linarith [p.hr, hk_pos])) p.hr
    linarith
  have h_contr : (p.r + 2 * k) * (p.kappa * I_x) ≥
      (p.r + 2 * k) * (p.r + k) * W x + p.kappa ^ 2 * I_00 := by
    have h_eq_scaled : (p.r + 2 * k) * (p.kappa * I_x) =
        (p.r + 2 * k) * (p.r + k) * W x + p.kappa * ((p.r + 2 * k) * I_W) := by
      have hk_eq : (p.r + k) * W x + p.kappa * I_W = p.kappa * I_x := h_eq_x
      rw [← hk_eq]; ring
    have h_bound_k : p.kappa ^ 2 * I_00 ≤ p.kappa * ((p.r + 2 * k) * I_W) := by
      calc p.kappa ^ 2 * I_00 = p.kappa * (p.kappa * I_00) := by ring
        _ ≤ p.kappa * ((p.r + 2 * k) * I_W) := mul_le_mul_of_nonneg_left h_bound_int p.kappa_pos.le
    linarith
  have h_contr2 : f x x * (p.r + 2 * k) * (p.kappa * I_x) ≥
      f x x * (p.r + 2 * k) * (p.r + k) * W x + (p.kappa * I_x) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_contr hf_xx_pos.le
    have h2 := mul_le_mul_of_nonneg_left h_Ix_sq (sq_nonneg p.kappa)
    ring_nf at h1 h2 ⊢
    linarith
  have h_strict_W : f x x ^ 2 * (p.r + 2 * k) * (p.r + k) <
      2 * (f x x * (p.r + 2 * k) * (p.r + k) * W x) := by
    have h_pos_fac : 0 < f x x * (p.r + 2 * k) * (p.r + k) :=
      mul_pos (mul_pos hf_xx_pos (by linarith [p.hr, hk_pos])) (by linarith [p.hr, hk_pos])
    have h_mul := mul_lt_mul_of_pos_left h2W h_pos_fac
    ring_nf at h_mul ⊢
    linarith
  ring_nf at h_quad h_contr2 h_strict_W
  linarith

private lemma matchingSection_inter_eq_Icc
    {f : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {lo hi x : ℝ}
    (_hx : x ∈ Set.Icc lo hi)
    (h_cont : ContinuousOn (fun y => f x y - W x - W y) (Set.Icc lo hi))
    (h_ord : (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi).OrdConnected)
    (h_ne : (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi).Nonempty) :
    matchingSection (matchingSet f W) x ∩ Set.Icc lo hi =
        Set.Icc (sInf (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi))
          (sSup (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi)) ∧
      sInf (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) ≤
        sSup (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) ∧
      sInf (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) ∈ Set.Icc lo hi ∧
      sSup (matchingSection (matchingSet f W) x ∩ Set.Icc lo hi) ∈ Set.Icc lo hi := by
  let S := matchingSection (matchingSet f W) x ∩ Set.Icc lo hi
  have hS_closed : IsClosed S := by
    have h_pre : (Set.Icc lo hi ∩ (fun y => f x y - W x - W y) ⁻¹' Set.Ici 0) = S := by
      ext y; simp [S, matchingSection, matchingSet, surplus, and_comm]
    rw [← h_pre]
    exact h_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h_bddBelow : BddBelow S := ⟨lo, fun y hy => hy.2.1⟩
  have h_bddAbove : BddAbove S := ⟨hi, fun y hy => hy.2.2⟩
  have ha_mem : sInf S ∈ S := hS_closed.csInf_mem h_ne h_bddBelow
  have hb_mem : sSup S ∈ S := hS_closed.csSup_mem h_ne h_bddAbove
  have h_eq : S = Set.Icc (sInf S) (sSup S) := by
    apply Set.Subset.antisymm
    · intro y hy
      exact ⟨csInf_le h_bddBelow hy, le_csSup h_bddAbove hy⟩
    · exact h_ord.out ha_mem hb_mem
  have h_le : sInf S ≤ sSup S := csInf_le h_bddBelow hb_mem
  exact ⟨h_eq, h_le, ha_mem.2, hb_mem.2⟩

/-- **Shimer-Smith (2000), Theorem 2 (PAM Sufficiency).**
Suppose `f` is symmetric, strictly positive, and `C^2` on `D = [lo, hi]` with `f_1 > 0`,
`f_12 > 0`, and `f`, `f_1`, `f_12` all log-supermodular on `I = (lo, hi)`. Then for any
continuous Bellman solution `W` (with zero-surplus boundaries of `μ`-measure zero):
1. Matching sections are convex (`HasConvexSectionsOn`),
2. Every type accepts itself (`HasDiagonalOn`),
3. The matching set forms a lattice (`IsLatticePAMOn`), and
4. The lower and upper matching boundary functions `a(x) ≤ b(x)` are both monotone on `D`. -/
theorem pam_of_logSupermodular
    {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hlo : lo ≤ hi)
    (hf_sym : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y = f y x)
    (hf_pos : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, 0 < f x y)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi,
      HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_12 u t)
    (hf_lspm : LogSupermodularOn f (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf1_lspm : LogSupermodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lspm : LogSupermodularOn f_12 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hzero : ∀ u ∈ Set.Ioo lo hi, μ {z ∈ Set.Icc lo hi | surplus f W u z = 0} = 0) :
    let D := Set.Icc lo hi
    let a : ℝ → ℝ := fun x => sInf (matchingSection (matchingSet f W) x ∩ D)
    let b : ℝ → ℝ := fun x => sSup (matchingSection (matchingSet f W) x ∩ D)
    HasConvexSectionsOn (matchingSet f W) D D ∧
      HasDiagonalOn (matchingSet f W) D ∧
      IsLatticePAMOn (matchingSet f W) D D ∧
      MonotoneOn a D ∧ MonotoneOn b D ∧
      (∀ x ∈ D, matchingSection (matchingSet f W) x ∩ D = Set.Icc (a x) (b x) ∧ a x ≤ b x) := by
  dsimp only
  let D := Set.Icc lo hi
  have hConv : HasConvexSectionsOn (matchingSet f W) D D :=
    convexSections_of_logSupermodular hlo hf_sym hf_cont hf1_cont hf12_cont
      hf_deriv hf1_deriv hf1_pos hf12_pos hf1_lspm hf12_lspm hW_cont hBell hzero
  have hf_inc : HasIncreasingDifferencesOn f D D :=
    hasIncreasingDifferencesOn_Icc_of_deriv_nonneg hf_cont hf1_cont hf_deriv hf1_deriv
      (fun u hu t ht => (hf12_pos u hu t ht).le)
  have hf_lspm_D : LogSupermodularOn f D D :=
    logSupermodularOn_Icc_of_Ioo hlo hf_cont (fun x hx y hy => (hf_pos x hx y hy).le) hf_lspm
  have hDiag : HasDiagonalOn (matchingSet f W) D :=
    equilibrium_hasDiagonal_of_logSupermodular hf_sym hf_pos hf_cont hf_inc hf_lspm_D
      hW_cont hConv hBell
  have hSym_M : IsSymmetricSet (matchingSet f W ∩ (D ×ˢ D)) := by
    intro x y ⟨hM, hxD, hyD⟩
    refine ⟨?_, hyD, hxD⟩
    change 0 ≤ surplus f W y x
    have : surplus f W y x = surplus f W x y := by
      simp only [surplus, hf_sym y hyD x hxD]; ring
    rw [this]; exact hM
  have h_pam_aux : IsLatticePAMOn (matchingSet f W ∩ (D ×ˢ D)) D D := by
    refine symmetric_convex_diagonal_implies_pamOn hSym_M ?_ ?_
    · intro x hx
      have h_eq : matchingSection (matchingSet f W ∩ (D ×ˢ D)) x ∩ D =
          matchingSection (matchingSet f W) x ∩ D := by
        ext y; simp [matchingSection, hx]
      rw [h_eq]; exact hConv x hx
    · intro x hx
      exact ⟨hDiag hx, hx, hx⟩
  have hPAM : IsLatticePAMOn (matchingSet f W) D D := by
    intro x₁ x₂ hx₁ hx₂ hx₁₂ y₁ y₂ hy₁ hy₂ hy₁₂ h12 h21
    have h_res := h_pam_aux hx₁ hx₂ hx₁₂ hy₁ hy₂ hy₁₂ ⟨h12, hx₁, hy₂⟩ ⟨h21, hx₂, hy₁⟩
    exact ⟨h_res.1.1, h_res.2.1⟩
  have hIcc : ∀ x ∈ D,
      matchingSection (matchingSet f W) x ∩ D =
          Set.Icc (sInf (matchingSection (matchingSet f W) x ∩ D))
            (sSup (matchingSection (matchingSet f W) x ∩ D)) ∧
        sInf (matchingSection (matchingSet f W) x ∩ D) ≤
          sSup (matchingSection (matchingSet f W) x ∩ D) ∧
        sInf (matchingSection (matchingSet f W) x ∩ D) ∈ D ∧
        sSup (matchingSection (matchingSet f W) x ∩ D) ∈ D := fun x hx =>
    matchingSection_inter_eq_Icc hx
      (((continuousOn_uncurry_fst hf_cont hx).sub continuousOn_const).sub hW_cont)
      (hConv x hx) ⟨x, hDiag hx, hx⟩
  have h_mono := (pam_iff_monotone_boundsOn_of_Icc
    (fun x hx => (hIcc x hx).1)
    (fun x hx => (hIcc x hx).2.1)
    (fun x hx => (hIcc x hx).2.2.1)
    (fun x hx => (hIcc x hx).2.2.2)).1 hPAM
  exact ⟨hConv, hDiag, hPAM, h_mono.1, h_mono.2, fun x hx => ⟨(hIcc x hx).1, (hIcc x hx).2.1⟩⟩

/-- **Shimer-Smith (2000), Theorem 2 (NAM Sufficiency).**
Suppose `f` is symmetric, strictly positive, and `C^2` on `D = [lo, hi]` with `f_1 > 0`,
`f_12 < 0`, and `f_1` and `-f_12` log-submodular on `I = (lo, hi)`. Then for any continuous
Bellman solution `W` (with zero-surplus boundaries of `μ`-measure zero):
1. Matching sections are convex (`HasConvexSectionsOn`),
2. The matching set satisfies the anti-lattice NAM condition (`IsAntiLatticeNAMOn`), and
3. The lower and upper matching boundary functions `a(x) ≤ b(x)` are both antitone on `D`. -/
theorem nam_of_logSubmodular
    {p : SearchParams} {f f_1 f_12 : ℝ → ℝ → ℝ} {μ : Measure ℝ} {W : ℝ → ℝ} {lo hi : ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Icc lo hi))]
    (hlo : lo ≤ hi)
    (hf_sym : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, f x y = f y x)
    (hf_pos : ∀ x ∈ Set.Icc lo hi, ∀ y ∈ Set.Icc lo hi, 0 < f x y)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf1_cont : ContinuousOn (Function.uncurry f_1) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf12_cont : ContinuousOn (Function.uncurry f_12) (Set.Icc lo hi ×ˢ Set.Icc lo hi))
    (hf_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ y ∈ Set.Icc lo hi,
      HasDerivAt (fun s => f s y) (f_1 t y) t)
    (hf1_deriv : ∀ t ∈ Set.Ioo lo hi, ∀ u ∈ Set.Ioo lo hi,
      HasDerivAt (fun y => f_1 u y) (f_12 u t) t)
    (hf1_pos : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, 0 < f_1 u t)
    (hf12_neg : ∀ u ∈ Set.Ioo lo hi, ∀ t ∈ Set.Ioo lo hi, f_12 u t < 0)
    (hf1_lsub : LogSubmodularOn f_1 (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hf12_lsub : LogSubmodularOn (fun u t => - f_12 u t) (Set.Ioo lo hi) (Set.Ioo lo hi))
    (hW_cont : ContinuousOn W (Set.Icc lo hi))
    (hBell : BellmanEqOn p f μ (Set.Icc lo hi) W)
    (hzero : ∀ u ∈ Set.Ioo lo hi, μ {z ∈ Set.Icc lo hi | surplus f W u z = 0} = 0) :
    let D := Set.Icc lo hi
    let a : ℝ → ℝ := fun x => sInf (matchingSection (matchingSet f W) x ∩ D)
    let b : ℝ → ℝ := fun x => sSup (matchingSection (matchingSet f W) x ∩ D)
    HasConvexSectionsOn (matchingSet f W) D D ∧
      IsAntiLatticeNAMOn (matchingSet f W) D D ∧
      AntitoneOn a D ∧ AntitoneOn b D ∧
      (∀ x ∈ D, matchingSection (matchingSet f W) x ∩ D = Set.Icc (a x) (b x) ∧ a x ≤ b x) := by
  dsimp only
  let D := Set.Icc lo hi
  let a : ℝ → ℝ := fun x => sInf (matchingSection (matchingSet f W) x ∩ D)
  let b : ℝ → ℝ := fun x => sSup (matchingSection (matchingSet f W) x ∩ D)
  have hConv : HasConvexSectionsOn (matchingSet f W) D D :=
    convexSections_of_logSubmodular hlo hf_sym hf_cont hf1_cont hf12_cont
      hf_deriv hf1_deriv hf1_pos hf12_neg hf1_lsub hf12_lsub hW_cont hBell hzero
  have h_ne : ∀ x ∈ D, (matchingSection (matchingSet f W) x ∩ D).Nonempty := by
    intro x hx
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h_bell := hBell x hx
    rw [h_empty, setIntegral_empty, mul_zero] at h_bell
    have hWx_zero : W x = 0 := (mul_eq_zero.1 h_bell).resolve_left p.hr.ne'
    have hS_pos : 0 < surplus f W x x := by
      change 0 < f x x - W x - W x
      rw [hWx_zero]
      linarith [hf_pos x hx x hx]
    exact Set.eq_empty_iff_forall_notMem.1 h_empty x ⟨hS_pos.le, hx⟩
  have hIcc : ∀ x ∈ D,
      matchingSection (matchingSet f W) x ∩ D = Set.Icc (a x) (b x) ∧
        a x ≤ b x ∧ a x ∈ D ∧ b x ∈ D := fun x hx =>
    matchingSection_inter_eq_Icc hx
      (((continuousOn_uncurry_fst hf_cont hx).sub continuousOn_const).sub hW_cont)
      (hConv x hx) (h_ne x hx)
  have hf_subm : ∀ ⦃x₁ x₂ : ℝ⦄, x₁ ∈ D → x₂ ∈ D → x₁ ≤ x₂ →
      ∀ ⦃y₁ y₂ : ℝ⦄, y₁ ∈ D → y₂ ∈ D → y₁ ≤ y₂ →
        f x₂ y₂ - f x₁ y₂ ≤ f x₂ y₁ - f x₁ y₁ :=
    hasDecreasingDifferencesOn_Icc_of_deriv_nonpos hf_cont hf1_cont hf_deriv hf1_deriv
      (fun u hu t ht => (hf12_neg u hu t ht).le)
  have hf1_ant := antitoneOn_f1_snd hf1_cont hf1_deriv
    (fun u hu t ht => (hf12_neg u hu t ht).le)
  have ha_ant : AntitoneOn a D := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    rcases eq_or_lt_of_le hx₁₂ with rfl | hx₁₂_lt
    · exact le_rfl
    · by_contra! ha_lt
      let y₁ := a x₁
      have hy₁_D : y₁ ∈ D := (hIcc x₁ hx₁).2.2.1
      have hy₁_lt_hi : y₁ < hi := lt_of_lt_of_le ha_lt (hIcc x₂ hx₂).2.2.1.2
      have hf_fst_lt : f x₁ y₁ < f x₂ y₁ := by
        have h_mono : StrictMonoOn (fun s => f s y₁) D := by
          refine strictMonoOn_of_deriv_pos (convex_Icc lo hi) ?_ ?_
          · exact hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hy₁_D⟩
          · intro t ht
            rw [interior_Icc] at ht
            rw [(hf_deriv t ht y₁ hy₁_D).deriv]
            let z_mid : ℝ := (y₁ + hi) / 2
            have hz_mid_Ioo : z_mid ∈ Set.Ioo lo hi :=
              ⟨by dsimp [z_mid]; linarith [hy₁_D.1, hy₁_lt_hi],
               by dsimp [z_mid]; linarith [hy₁_lt_hi]⟩
            have hz_mid_D : z_mid ∈ D := Set.Ioo_subset_Icc_self hz_mid_Ioo
            have hy₁_le_z : y₁ ≤ z_mid := by dsimp [z_mid]; linarith [hy₁_lt_hi]
            exact lt_of_lt_of_le (hf1_pos t ht z_mid hz_mid_Ioo) ((hf1_ant t ht) hy₁_D hz_mid_D hy₁_le_z)
        exact h_mono hx₁ hx₂ hx₁₂_lt
      have hy₁_in_M₁ : y₁ ∈ matchingSection (matchingSet f W) x₁ ∩ D := by
        rw [(hIcc x₁ hx₁).1]
        exact ⟨le_rfl, (hIcc x₁ hx₁).2.1⟩
      have hy₁_not_M₂ : y₁ ∉ matchingSection (matchingSet f W) x₂ ∩ D := by
        rw [(hIcc x₂ hx₂).1]
        intro hmem
        exact ha_lt.not_ge hmem.1
      have hS₁_nonneg : 0 ≤ surplus f W x₁ y₁ := hy₁_in_M₁.1
      have hS₂_neg : surplus f W x₂ y₁ < 0 := by
        by_contra! h_ge
        exact hy₁_not_M₂ ⟨h_ge, hy₁_D⟩
      have hW_diff_gt : f x₂ y₁ - f x₁ y₁ < W x₂ - W x₁ := by
        have h1 : W x₁ + W y₁ ≤ f x₁ y₁ := by
          have : 0 ≤ f x₁ y₁ - W x₁ - W y₁ := hS₁_nonneg; linarith
        have h2 : f x₂ y₁ < W x₂ + W y₁ := by
          have : f x₂ y₁ - W x₂ - W y₁ < 0 := hS₂_neg; linarith
        linarith
      have hf_diff_pos : 0 < f x₂ y₁ - f x₁ y₁ := sub_pos.2 hf_fst_lt
      have hW_diff_pos : 0 < W x₂ - W x₁ := hf_diff_pos.trans hW_diff_gt
      let M₁ := matchingSection (matchingSet f W) x₁ ∩ D
      let M₂ := matchingSection (matchingSet f W) x₂ ∩ D
      have hM₁_meas : MeasurableSet M₁ :=
        measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx₁) hW_cont
      have hM₂_meas : MeasurableSet M₂ :=
        measurableSet_matchingSection_inter f W (continuousOn_uncurry_fst hf_cont hx₂) hW_cont
      have hM₂_fin : μ M₂ ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top).ne
      have hS₁_int_D : IntegrableOn (fun y => max (f x₁ y - W y - W x₁) 0) D μ :=
        continuousOn_Icc_integrableOn
          ((((continuousOn_uncurry_fst hf_cont hx₁).sub hW_cont).sub continuousOn_const).sup
            continuousOn_const)
      have hS₁_nonneg_D : 0 ≤ᵐ[μ.restrict D] fun y => max (f x₁ y - W y - W x₁) 0 :=
        Eventually.of_forall fun y => le_max_right _ _
      have h_bell₁_ge : p.kappa * ∫ y in M₂, surplus f W x₁ y ∂μ ≤ p.r * W x₁ := by
        have h_eq1 : ∫ y in M₁, surplus f W x₁ y ∂μ =
            ∫ y in D, max (f x₁ y - W y - W x₁) 0 ∂μ :=
          setIntegral_matchingSection_surplus_eq_max measurableSet_Icc hM₁_meas
        have h_mono_set := setIntegral_mono_set hS₁_int_D hS₁_nonneg_D
          (Eventually.of_forall fun y hy => hy.2 : M₂ ≤ᵐ[μ] D)
        have h_surp1_int : IntegrableOn (fun y => surplus f W x₁ y) M₂ μ :=
          (continuousOn_Icc_integrableOn
            (((continuousOn_uncurry_fst hf_cont hx₁).sub continuousOn_const).sub hW_cont)).mono_set
            Set.inter_subset_right
        have h_mono_pt : ∫ y in M₂, surplus f W x₁ y ∂μ ≤
            ∫ y in M₂, max (f x₁ y - W y - W x₁) 0 ∂μ := by
          refine setIntegral_mono_on h_surp1_int (hS₁_int_D.mono_set Set.inter_subset_right)
            hM₂_meas fun y _ => ?_
          have : surplus f W x₁ y = f x₁ y - W y - W x₁ := by simp only [surplus]; ring
          rw [this]; exact le_max_left _ _
        have h_b1 := hBell x₁ hx₁
        rw [h_eq1] at h_b1
        nlinarith [p.kappa_pos, h_mono_set, h_mono_pt, h_b1]
      have h_bell₂ : p.r * W x₂ = p.kappa * ∫ y in M₂, surplus f W x₂ y ∂μ := hBell x₂ hx₂
      have hf_diff_int : IntegrableOn (fun y => f x₂ y - f x₁ y) M₂ μ :=
        (continuousOn_Icc_integrableOn
          ((continuousOn_uncurry_fst hf_cont hx₂).sub (continuousOn_uncurry_fst hf_cont hx₁))).mono_set
          Set.inter_subset_right
      have h_surp1_int : IntegrableOn (fun y => surplus f W x₁ y) M₂ μ :=
        (continuousOn_Icc_integrableOn
          (((continuousOn_uncurry_fst hf_cont hx₁).sub continuousOn_const).sub hW_cont)).mono_set
          Set.inter_subset_right
      have h_surp2_int : IntegrableOn (fun y => surplus f W x₂ y) M₂ μ :=
        (continuousOn_Icc_integrableOn
          (((continuousOn_uncurry_fst hf_cont hx₂).sub continuousOn_const).sub hW_cont)).mono_set
          Set.inter_subset_right
      have h_sub_id : ∫ y in M₂, surplus f W x₂ y ∂μ - ∫ y in M₂, surplus f W x₁ y ∂μ =
          ∫ y in M₂, (f x₂ y - f x₁ y) ∂μ - μ.real M₂ * (W x₂ - W x₁) := by
        rw [← integral_sub h_surp2_int h_surp1_int]
        have h_rw : (fun y => surplus f W x₂ y - surplus f W x₁ y) =
            fun y => (f x₂ y - f x₁ y) - (W x₂ - W x₁) := by
          ext y; simp only [surplus]; ring
        rw [h_rw, integral_sub hf_diff_int (integrableOn_const (C := W x₂ - W x₁) (hs := hM₂_fin)),
          setIntegral_const, smul_eq_mul]
      have h_int_diff_le : ∫ y in M₂, (f x₂ y - f x₁ y) ∂μ ≤ μ.real M₂ * (f x₂ y₁ - f x₁ y₁) := by
        have h_pt_le : ∀ y ∈ M₂, f x₂ y - f x₁ y ≤ f x₂ y₁ - f x₁ y₁ := fun y hy => by
          have hy_ge : y₁ ≤ y := by
            have hy_mem : y ∈ matchingSection (matchingSet f W) x₂ ∩ D := hy
            rw [(hIcc x₂ hx₂).1] at hy_mem
            exact ha_lt.le.trans hy_mem.1
          exact hf_subm hx₁ hx₂ hx₁₂_lt.le hy₁_D hy.2 hy_ge
        have h_mono := setIntegral_mono_on hf_diff_int
          (integrableOn_const (C := f x₂ y₁ - f x₁ y₁) (hs := hM₂_fin)) hM₂_meas h_pt_le
        rwa [setIntegral_const, smul_eq_mul] at h_mono
      have hm_nonneg : 0 ≤ μ.real M₂ := by unfold Measure.real; exact ENNReal.toReal_nonneg
      nlinarith [p.hr, p.kappa_pos, h_bell₁_ge, h_bell₂, h_sub_id, h_int_diff_le,
        mul_le_mul_of_nonneg_left hW_diff_gt.le hm_nonneg]
  have hSym_M : IsSymmetricSet (matchingSet f W ∩ (D ×ˢ D)) := by
    intro x y ⟨hM, hxD, hyD⟩
    refine ⟨?_, hyD, hxD⟩
    change 0 ≤ surplus f W y x
    have : surplus f W y x = surplus f W x y := by
      simp only [surplus, hf_sym y hyD x hxD]; ring
    rw [this]; exact hM
  have h_nam_aux : AntitoneOn b D ∧ IsAntiLatticeNAMOn (matchingSet f W ∩ (D ×ˢ D)) D D := by
    refine symmetric_convex_antitone_lower_implies_namOn hSym_M ?_
      (fun x hx => (hIcc x hx).2.1) (fun x hx => (hIcc x hx).2.2.1)
      (fun x hx => (hIcc x hx).2.2.2) ha_ant
    intro x hx
    have h_eq : matchingSection (matchingSet f W ∩ (D ×ˢ D)) x ∩ D =
        matchingSection (matchingSet f W) x ∩ D := by
      ext y; simp [matchingSection, hx]
    rw [h_eq]; exact (hIcc x hx).1
  have hNAM : IsAntiLatticeNAMOn (matchingSet f W) D D := by
    intro x₁ x₂ hx₁ hx₂ hx₁₂ y₁ y₂ hy₁ hy₂ hy₁₂ h11 h22
    have h_res := h_nam_aux.2 hx₁ hx₂ hx₁₂ hy₁ hy₂ hy₁₂ ⟨h11, hx₁, hy₁⟩ ⟨h22, hx₂, hy₂⟩
    exact ⟨h_res.1.1, h_res.2.1⟩
  exact ⟨hConv, hNAM, ha_ant, h_nam_aux.1, fun x hx => ⟨(hIcc x hx).1, (hIcc x hx).2.1⟩⟩

/-!
## 7. Concrete Smooth Witnesses Connecting Existence, Theorem 1, and Theorem 2

We provide explicit smooth instances that simultaneously satisfy:
- `BellmanEqOn` via `bellman_value_exists_unique` (or exact closed-form `SteadyStateEquilibriumOn`),
- the Bellman envelope derivative `bellman_hasDerivAt_rho`,
- Theorem 1 quasiconcavity (`surplus_quasiconcave_of_logSupermodular`,
  `surplus_quasiconcave_of_strict_logSupermodular`, `surplus_quasiconcave_of_logSubmodular`),
- Theorem 2 sorting (`pam_of_logSupermodular` and `nam_of_logSubmodular`).
-/

/-- **Smooth PAM Bellman witness (`f x y = exp (x * y)` on `[1, 2]`).**
Combines contraction existence (`bellman_value_exists_unique`), the Bellman envelope
derivative (`bellman_hasDerivAt_rho`), strict quasiconcavity (`surplus_quasiconcave_of_strict_logSupermodular`),
and Theorem 2 PAM sorting (`pam_of_logSupermodular`). -/
theorem smooth_pam_bellman_witness :
    let p : SearchParams := ⟨2000, 1, 1, by norm_num, by norm_num, by norm_num⟩
    let lo : ℝ := 1
    let hi : ℝ := 2
    let D : Set ℝ := Set.Icc lo hi
    let I : Set ℝ := Set.Ioo lo hi
    let f : ℝ → ℝ → ℝ := fun x y => Real.exp (x * y)
    let f_1 : ℝ → ℝ → ℝ := fun x y => y * Real.exp (x * y)
    ∃ W : ℝ → ℝ,
      ContinuousOn W D ∧
      BellmanEqOn p f volume D W ∧
      (∀ x ∈ I, HasDerivAt W
        ((rho p * ∫ y in matchingSection (matchingSet f W) x ∩ D, f_1 x y ∂volume) /
          (2 * p.r + rho p * (volume (matchingSection (matchingSet f W) x ∩ D)).toReal)) x) ∧
      (∀ x ∈ I,
        (∀ c : ℝ, {y ∈ D | c ≤ surplus f W x y}.OrdConnected) ∧
        (∀ y₁ ∈ D, ∀ y₂ ∈ D, ∀ y ∈ Set.Icc y₁ y₂,
          min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y) ∧
        (∀ y₀ ∈ I, f_1 y₀ x - bellmanDerivExpr p f f_1 volume W lo hi y₀ = 0 →
          ∀ y ∈ D, y ≠ y₀ → surplus f W x y < surplus f W x y₀)) ∧
      HasConvexSectionsOn (matchingSet f W) D D ∧
      HasDiagonalOn (matchingSet f W) D ∧
      IsLatticePAMOn (matchingSet f W) D D ∧
      MonotoneOn (fun x => sInf (matchingSection (matchingSet f W) x ∩ D)) D ∧
      MonotoneOn (fun x => sSup (matchingSection (matchingSet f W) x ∩ D)) D := by
  let p : SearchParams := ⟨2000, 1, 1, by norm_num, by norm_num, by norm_num⟩
  let lo : ℝ := 1
  let hi : ℝ := 2
  have hlo : lo ≤ hi := by norm_num
  let D : Set ℝ := Set.Icc lo hi
  let I : Set ℝ := Set.Ioo lo hi
  let f : ℝ → ℝ → ℝ := fun x y => Real.exp (x * y)
  let f_1 : ℝ → ℝ → ℝ := fun x y => y * Real.exp (x * y)
  let f_12 : ℝ → ℝ → ℝ := fun x y => (1 + x * y) * Real.exp (x * y)
  have hf_cont : ContinuousOn (Function.uncurry f) (D ×ˢ D) :=
    (Real.continuous_exp.comp (continuous_fst.mul continuous_snd)).continuousOn
  have hf1_cont : ContinuousOn (Function.uncurry f_1) (D ×ˢ D) :=
    (continuous_snd.mul (Real.continuous_exp.comp (continuous_fst.mul continuous_snd))).continuousOn
  have hf12_cont : ContinuousOn (Function.uncurry f_12) (D ×ˢ D) :=
    ((continuous_const.add (continuous_fst.mul continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_fst.mul continuous_snd))).continuousOn
  obtain ⟨hW_cont, _, hW_bell, _⟩ := bellman_value_exists_unique p volume hlo hf_cont
  let W := bellmanValue p volume hlo hf_cont
  have hf_sym : ∀ x ∈ D, ∀ y ∈ D, f x y = f y x := fun x _ y _ => by
    simp only [f, mul_comm]
  have hf_pos : ∀ x ∈ D, ∀ y ∈ D, 0 < f x y := fun x _ y _ => Real.exp_pos _
  have hf_deriv : ∀ t ∈ I, ∀ y ∈ D, HasDerivAt (fun s => f s y) (f_1 t y) t := by
    intro t _ y _
    simpa [f, f_1, mul_comm, one_mul] using ((hasDerivAt_id t).mul_const y).exp
  have hf1_deriv : ∀ t ∈ I, ∀ u ∈ I, HasDerivAt (fun y => f_1 u y) (f_12 u t) t := by
    intro t _ u _
    have hd := (hasDerivAt_id t).mul (((hasDerivAt_const t u).mul (hasDerivAt_id t)).exp)
    convert hd using 1
    · ext y; simp [f_1]
    · simp [f_12]; ring
  have hf1_pos : ∀ u ∈ I, ∀ t ∈ I, 0 < f_1 u t := fun u _ t ht =>
    mul_pos (by linarith [ht.1]) (Real.exp_pos _)
  have hf12_pos : ∀ u ∈ I, ∀ t ∈ I, 0 < f_12 u t := fun u hu t ht =>
    mul_pos (by nlinarith [hu.1, ht.1]) (Real.exp_pos _)
  have hf_lspm : LogSupermodularOn f I I := by
    refine ⟨fun x _ y _ => (Real.exp_pos _).le, ?_⟩
    intro x₁ x₂ _ _ hx y₁ y₂ _ _ hy
    dsimp [f]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hf1_lspm : LogSupermodularOn f_1 I I := by
    refine ⟨fun x hx y hy => (hf1_pos x hx y hy).le, ?_⟩
    intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
    dsimp [f_1]
    have h_mul : f x₁ y₂ * f x₂ y₁ ≤ f x₁ y₁ * f x₂ y₂ :=
      hf_lspm.2 hx₁ hx₂ hx hy₁ hy₂ hy
    have h_pos_y : 0 ≤ y₁ * y₂ := mul_nonneg (by linarith [hy₁.1]) (by linarith [hy₂.1])
    have h1 := mul_le_mul_of_nonneg_left h_mul h_pos_y
    linarith
  have hf12_lspm : LogSupermodularOn f_12 I I := by
    have hg_lspm : LogSupermodularOn (fun x y => 1 + x * y) I I := by
      refine ⟨fun x hx y hy => by nlinarith [hx.1, hy.1], ?_⟩
      intro x₁ x₂ _ _ hx y₁ y₂ _ _ hy
      nlinarith
    exact hg_lspm.mul hf_lspm
  have h_half : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h_exp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hp := Real.exp_pos (1 / 2 : ℝ)
    have h_mul := mul_le_mul_of_nonneg_left h_half hp.le
    rw [mul_inv_cancel₀ hp.ne'] at h_mul
    linarith
  have h_exp_4 : Real.exp 4 ≤ 256 := by
    have h4 : (4 : ℝ) = ((8 : ℕ) : ℝ) * (1 / 2) := by norm_num
    rw [h4, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h_exp_half 8).trans (by norm_num)
  have h_coeff : bellmanContractionCoeff p volume D ≤ 1 / 8000000 := by
    unfold bellmanContractionCoeff SearchParams.kappa D
    dsimp [p, lo, hi]
    rw [Real.volume_real_Icc]
    norm_num
  have hW_lt : ∀ x ∈ D, W x < 1 / 4 := fun x hx => by
    have h_le : W x ≤ bellmanContractionCoeff p volume D * 256 :=
      bellmanValue_le_bound (p := p) (μ := volume) (M_f := 256) hlo hf_cont (by norm_num)
        (fun u hu v hv => (Real.exp_le_exp.2 (by nlinarith [hu.1, hu.2, hv.1, hv.2])).trans h_exp_4) hx
    have : bellmanContractionCoeff p volume D * 256 ≤ (1 / 8000000) * 256 :=
      mul_le_mul_of_nonneg_right h_coeff (by norm_num)
    linarith
  have hS_pos : ∀ x ∈ D, ∀ y ∈ D, 0 < surplus f W x y := fun x hx y hy => by
    have hf_ge : 1 ≤ f x y := Real.one_le_exp (by nlinarith [hx.1, hy.1])
    change 0 < f x y - W x - W y
    linarith [hW_lt x hx, hW_lt y hy]
  have hzero : ∀ u ∈ I, volume {z ∈ D | surplus f W u z = 0} = 0 := fun u hu => by
    have h_emp : {z ∈ D | surplus f W u z = 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzD
      exact (hS_pos u (Set.Ioo_subset_Icc_self hu) z hzD).ne'
    rw [h_emp, measure_empty]
  have h_no_zero_stat : ∀ x ∈ I, ∀ y₀ ∈ I,
      f_1 y₀ x - bellmanDerivExpr p f f_1 volume W lo hi y₀ = 0 →
        ∀ z ∈ D, surplus f W y₀ z ≠ 0 := fun _ _ y₀ hy₀ _ z hz =>
    (hS_pos y₀ (Set.Ioo_subset_Icc_self hy₀) z hz).ne'
  have h_env : ∀ x ∈ I, HasDerivAt W
      ((rho p * ∫ y in matchingSection (matchingSet f W) x ∩ D, f_1 x y ∂volume) /
        (2 * p.r + rho p * (volume (matchingSection (matchingSet f W) x ∩ D)).toReal)) x :=
    fun x hx => bellman_hasDerivAt_rho hf_cont hf1_cont hf_deriv hW_cont hW_bell hx (hzero x hx)
  have h_strict_qc : ∀ x ∈ I,
      (∀ c : ℝ, {y ∈ D | c ≤ surplus f W x y}.OrdConnected) ∧
      (∀ y₁ ∈ D, ∀ y₂ ∈ D, ∀ y ∈ Set.Icc y₁ y₂,
        min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y) ∧
      (∀ y₀ ∈ I, f_1 y₀ x - bellmanDerivExpr p f f_1 volume W lo hi y₀ = 0 →
        ∀ y ∈ D, y ≠ y₀ → surplus f W x y < surplus f W x y₀) := by
    intro x hx
    refine surplus_quasiconcave_of_strict_logSupermodular hx hf_sym hf_cont hf1_cont hf12_cont
      hf_deriv hf1_deriv hf1_pos hf12_pos hf12_lspm ?_ hW_cont hW_bell hzero (h_no_zero_stat x hx)
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    have hx_pos : 0 < x := by linarith [hx.1]
    have h_rw : ∀ u, f_12 u x / f_1 u x = (1 + u * x) / x := fun u => by
      dsimp [f_12, f_1]
      field_simp [hx_pos.ne', (Real.exp_pos (u * x)).ne']
    dsimp only
    rw [h_rw u₁, h_rw u₂]
    exact div_lt_div_of_pos_right (by nlinarith [hx_pos]) hx_pos
  have hPAM := pam_of_logSupermodular hlo hf_sym hf_pos hf_cont hf1_cont hf12_cont
    hf_deriv hf1_deriv hf1_pos hf12_pos hf_lspm hf1_lspm hf12_lspm hW_cont hW_bell hzero
  exact ⟨W, hW_cont, hW_bell, h_env, h_strict_qc,
    hPAM.1, hPAM.2.1, hPAM.2.2.1, hPAM.2.2.2.1, hPAM.2.2.2.2.1⟩

/-- **Smooth PAM full steady-state equilibrium witness (`f x y = x * y` on `[1, 2]`).**
Provides an explicit coupled steady state (`SteadyStateEquilibriumOn`) matching the
contraction fixed point (`bellmanValue`), Bellman envelope derivative (`bellman_hasDerivAt_rho`),
Theorem 1 quasiconcavity, and Theorem 2 PAM sorting. -/
theorem smooth_pam_steady_state_witness :
    let p : SearchParams := ⟨1, 2, 4, by norm_num, by norm_num, by norm_num⟩
    let lo : ℝ := 1
    let hi : ℝ := 2
    let D : Set ℝ := Set.Icc lo hi
    let f : ℝ → ℝ → ℝ := fun x y => x * y
    let ℓ : ℝ → ℝ := fun _ => 3 / 2
    let u : ℝ → ℝ := fun _ => 1
    let W : ℝ → ℝ := fun x => x / 4 - 3 / 56
    let μ := (volume.restrict D).withDensity (fun y => ENNReal.ofReal (u y))
    have hμ_fin : IsFiniteMeasure (μ.restrict D) := by
      dsimp [μ, u]
      rw [ENNReal.ofReal_one]
      change IsFiniteMeasure (((volume.restrict D).withDensity 1).restrict D)
      rw [withDensity_one,
        Measure.restrict_restrict (measurableSet_Icc : MeasurableSet D), Set.inter_self]
      infer_instance
    SteadyStateEquilibriumOn p f volume ℓ D W u ∧
      (∀ x ∈ D, W x = @bellmanValue p μ lo hi (by norm_num : lo ≤ hi) hμ_fin f
        ((continuous_fst.mul continuous_snd).continuousOn) x) ∧
      (∀ x ∈ Set.Ioo lo hi, HasDerivAt W (1 / 4) x) ∧
      HasConvexSectionsOn (matchingSet f W) D D ∧
      HasDiagonalOn (matchingSet f W) D ∧
      IsLatticePAMOn (matchingSet f W) D D ∧
      MonotoneOn (fun x => sInf (matchingSection (matchingSet f W) x ∩ D)) D ∧
      MonotoneOn (fun x => sSup (matchingSection (matchingSet f W) x ∩ D)) D := by
  let p : SearchParams := ⟨1, 2, 4, by norm_num, by norm_num, by norm_num⟩
  let lo : ℝ := 1
  let hi : ℝ := 2
  have hlo : lo ≤ hi := by norm_num
  let D : Set ℝ := Set.Icc lo hi
  let I : Set ℝ := Set.Ioo lo hi
  let f : ℝ → ℝ → ℝ := fun x y => x * y
  let f_1 : ℝ → ℝ → ℝ := fun _ y => y
  let f_12 : ℝ → ℝ → ℝ := fun _ _ => 1
  let ℓ : ℝ → ℝ := fun _ => 3 / 2
  let u : ℝ → ℝ := fun _ => 1
  let W : ℝ → ℝ := fun x => x / 4 - 3 / 56
  let μ := (volume.restrict D).withDensity (fun y => ENNReal.ofReal (u y))
  have hf_cont : ContinuousOn (Function.uncurry f) (D ×ˢ D) :=
    (continuous_fst.mul continuous_snd).continuousOn
  have hf1_cont : ContinuousOn (Function.uncurry f_1) (D ×ˢ D) :=
    continuous_snd.continuousOn
  have hf12_cont : ContinuousOn (Function.uncurry f_12) (D ×ˢ D) :=
    continuous_const.continuousOn
  have hW_full_cont : Continuous W :=
    (continuous_id.div_const 4).sub continuous_const
  have hW_cont : ContinuousOn W D := hW_full_cont.continuousOn
  have hμ_eq : μ = volume.restrict D := by
    dsimp [μ, u]
    rw [ENNReal.ofReal_one]
    exact withDensity_one
  have h_fin : IsFiniteMeasure (μ.restrict D) := by
    rw [hμ_eq, Measure.restrict_restrict (measurableSet_Icc : MeasurableSet D), Set.inter_self]
    infer_instance
  have hS_pos : ∀ x ∈ D, ∀ y ∈ D, 0 < surplus f W x y := fun x hx y hy => by
    change 0 < x * y - (x / 4 - 3 / 56) - (y / 4 - 3 / 56)
    have h_eq : x * y - (x / 4 - 3 / 56) - (y / 4 - 3 / 56) =
        (x - 1 / 4) * (y - 1 / 4) + 5 / 112 := by ring
    rw [h_eq]
    nlinarith [hx.1, hy.1]
  have hM_eq : ∀ x ∈ D, matchingSection (matchingSet f W) x ∩ D = D := by
    intro x hx
    ext y
    exact ⟨fun hy => hy.2, fun hy => ⟨(hS_pos x hx y hy).le, hy⟩⟩
  have h_int_const1 : ∫ _ in D, (1 : ℝ) ∂volume = 1 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    norm_num [lo, hi]
  have h_int_y : ∫ y in D, y ∂volume = 3 / 2 := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : lo ≤ hi)]
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => by simpa using (hasDerivAt_id t).pow 2 |>.div_const 2)
      (continuous_id.intervalIntegrable lo hi)
    dsimp at h_ftc
    rw [h_ftc]
    norm_num [lo, hi]
  have h_set_eq_vol : ∀ (g : ℝ → ℝ), ∫ y in D, g y ∂μ = ∫ y in D, g y ∂volume := by
    intro g
    rw [hμ_eq, Measure.restrict_restrict (measurableSet_Icc : MeasurableSet D), Set.inter_self]
  have hBell : BellmanEqOn p f μ D W := by
    intro x hx
    rw [hM_eq x hx, h_set_eq_vol]
    have h_rw2 : (fun y => surplus f W x y) =
        fun y => (x - 1 / 4) * y + (3 / 28 - x / 4) := by
      ext y; simp only [surplus, f, W]; ring
    rw [h_rw2]
    have h1 : IntegrableOn (fun y => (x - 1 / 4) * y) D volume :=
      continuousOn_Icc_integrableOn (continuousOn_const.mul continuousOn_id)
    have h2 : IntegrableOn (fun _ : ℝ => 3 / 28 - x / 4) D volume :=
      integrableOn_const (C := 3 / 28 - x / 4) (hs := measure_Icc_lt_top.ne)
    rw [integral_add h1 h2, integral_const_mul, h_int_y, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc]
    norm_num [p, SearchParams.kappa, W, lo, hi]
    ring
  have hFlow : FlowBalanceEqOn p volume ℓ (matchingSet f W) D u := by
    intro x hx
    rw [hM_eq x hx]
    change 1 = p.δ * (3 / 2) / (p.δ + p.α * ∫ _ in D, (1 : ℝ) ∂volume)
    rw [h_int_const1]
    norm_num [p]
  have hEq : SteadyStateEquilibriumOn p f volume ℓ D W u :=
    ⟨fun _ _ => by norm_num [u], hBell, hFlow⟩
  have h_uniq : ∀ x ∈ D, W x = bellmanValue p μ hlo hf_cont x := by
    obtain ⟨_, _, _, h_eq_uniq⟩ := bellman_value_exists_unique p μ hlo hf_cont
    exact h_eq_uniq W hW_full_cont.measurable
      ⟨2 / 4 - 3 / 56, by
        rintro _ ⟨y, hy, rfl⟩
        dsimp only
        rw [abs_of_nonneg (by dsimp [W]; linarith [hy.1])]
        dsimp [W]; linarith [hy.2]⟩
      hBell
  have h_deriv_W : ∀ x ∈ I, HasDerivAt W (1 / 4) x := by
    intro x _
    have hd := ((hasDerivAt_id x).div_const 4).sub_const (3 / 56 : ℝ)
    convert hd using 1
    ext t; simp [W]
  have hf_sym : ∀ x ∈ D, ∀ y ∈ D, f x y = f y x := fun x _ y _ => mul_comm x y
  have hf_pos : ∀ x ∈ D, ∀ y ∈ D, 0 < f x y := fun x hx y hy =>
    mul_pos (by linarith [hx.1]) (by linarith [hy.1])
  have hf_deriv : ∀ t ∈ I, ∀ y ∈ D, HasDerivAt (fun s => f s y) (f_1 t y) t := fun t _ y _ => by
    simpa [f, f_1] using (hasDerivAt_id t).mul_const y
  have hf1_deriv : ∀ t ∈ I, ∀ u ∈ I, HasDerivAt (fun y => f_1 u y) (f_12 u t) t := fun t _ _ _ =>
    hasDerivAt_id t
  have hf1_pos : ∀ u ∈ I, ∀ t ∈ I, 0 < f_1 u t := fun _ _ t ht => by linarith [ht.1]
  have hf12_pos : ∀ u ∈ I, ∀ t ∈ I, 0 < f_12 u t := fun _ _ _ _ => by norm_num [f_12]
  have hf_lspm : LogSupermodularOn f I I :=
    ⟨fun x hx y hy => (hf_pos x (Set.Ioo_subset_Icc_self hx) y (Set.Ioo_subset_Icc_self hy)).le,
      fun x₁ x₂ _ _ _ y₁ y₂ _ _ _ => by dsimp [f]; nlinarith⟩
  have hf1_lspm : LogSupermodularOn f_1 I I :=
    ⟨fun u hu t ht => (hf1_pos u hu t ht).le,
      fun _ _ _ _ _ y₁ y₂ _ _ _ => by dsimp [f_1]; nlinarith⟩
  have hf12_lspm : LogSupermodularOn f_12 I I :=
    ⟨fun _ _ _ _ => by norm_num [f_12], fun _ _ _ _ _ _ _ _ _ _ => by norm_num [f_12]⟩
  have hzero : ∀ u₀ ∈ I, μ {z ∈ D | surplus f W u₀ z = 0} = 0 := fun u₀ hu₀ => by
    have h_emp : {z ∈ D | surplus f W u₀ z = 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzD
      exact (hS_pos u₀ (Set.Ioo_subset_Icc_self hu₀) z hzD).ne'
    rw [h_emp, measure_empty]
  have hPAM := pam_of_logSupermodular hlo hf_sym hf_pos hf_cont hf1_cont hf12_cont
    hf_deriv hf1_deriv hf1_pos hf12_pos hf_lspm hf1_lspm hf12_lspm hW_cont hBell hzero
  exact ⟨hEq, h_uniq, h_deriv_W, hPAM.1, hPAM.2.1, hPAM.2.2.1, hPAM.2.2.2.1, hPAM.2.2.2.2.1⟩

/-- **Smooth NAM Bellman witness (`f x y = 10 + 4 * x + 4 * y - x * y` on `[1, 2]`).**
Combines contraction existence (`bellman_value_exists_unique`), the Bellman envelope
derivative (`bellman_hasDerivAt_rho`), quasiconcavity (`surplus_quasiconcave_of_logSubmodular`),
and Theorem 2 NAM sorting (`nam_of_logSubmodular`). -/
theorem smooth_nam_bellman_witness :
    let p : SearchParams := ⟨10, 1, 1, by norm_num, by norm_num, by norm_num⟩
    let lo : ℝ := 1
    let hi : ℝ := 2
    let D : Set ℝ := Set.Icc lo hi
    let I : Set ℝ := Set.Ioo lo hi
    let f : ℝ → ℝ → ℝ := fun x y => 10 + 4 * x + 4 * y - x * y
    let f_1 : ℝ → ℝ → ℝ := fun _ y => 4 - y
    ∃ W : ℝ → ℝ,
      ContinuousOn W D ∧
      BellmanEqOn p f volume D W ∧
      (∀ x ∈ I, HasDerivAt W
        ((rho p * ∫ y in matchingSection (matchingSet f W) x ∩ D, f_1 x y ∂volume) /
          (2 * p.r + rho p * (volume (matchingSection (matchingSet f W) x ∩ D)).toReal)) x) ∧
      (∀ x ∈ D, ∀ y₁ ∈ D, ∀ y₂ ∈ D, ∀ y ∈ Set.Icc y₁ y₂,
        min (surplus f W x y₁) (surplus f W x y₂) ≤ surplus f W x y) ∧
      HasConvexSectionsOn (matchingSet f W) D D ∧
      IsAntiLatticeNAMOn (matchingSet f W) D D ∧
      AntitoneOn (fun x => sInf (matchingSection (matchingSet f W) x ∩ D)) D ∧
      AntitoneOn (fun x => sSup (matchingSection (matchingSet f W) x ∩ D)) D := by
  let p : SearchParams := ⟨10, 1, 1, by norm_num, by norm_num, by norm_num⟩
  let lo : ℝ := 1
  let hi : ℝ := 2
  have hlo : lo ≤ hi := by norm_num
  let D : Set ℝ := Set.Icc lo hi
  let I : Set ℝ := Set.Ioo lo hi
  let f : ℝ → ℝ → ℝ := fun x y => 10 + 4 * x + 4 * y - x * y
  let f_1 : ℝ → ℝ → ℝ := fun _ y => 4 - y
  let f_12 : ℝ → ℝ → ℝ := fun _ _ => -1
  have hf_cont : ContinuousOn (Function.uncurry f) (D ×ˢ D) :=
    (((continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd)).sub
      (continuous_fst.mul continuous_snd)).continuousOn
  have hf1_cont : ContinuousOn (Function.uncurry f_1) (D ×ˢ D) :=
    (continuous_const.sub continuous_snd).continuousOn
  have hf12_cont : ContinuousOn (Function.uncurry f_12) (D ×ˢ D) :=
    continuous_const.continuousOn
  obtain ⟨hW_cont, _, hW_bell, _⟩ := bellman_value_exists_unique p volume hlo hf_cont
  let W := bellmanValue p volume hlo hf_cont
  have hf_sym : ∀ x ∈ D, ∀ y ∈ D, f x y = f y x := fun x _ y _ => by
    dsimp [f]; ring
  have hf_pos : ∀ x ∈ D, ∀ y ∈ D, 0 < f x y := fun x hx y hy => by
    dsimp [f]; nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hf_deriv : ∀ t ∈ I, ∀ y ∈ D, HasDerivAt (fun s => f s y) (f_1 t y) t := by
    intro t _ y _
    have hd := (((hasDerivAt_const t (10 : ℝ)).add ((hasDerivAt_id t).const_mul 4)).add
      (hasDerivAt_const t (4 * y))).sub ((hasDerivAt_id t).mul_const y)
    convert hd using 1
    · ext s; simp [f]
    · simp [f_1]
  have hf1_deriv : ∀ t ∈ I, ∀ u ∈ I, HasDerivAt (fun y => f_1 u y) (f_12 u t) t := by
    intro t _ _ _
    have hd := (hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id t)
    convert hd using 1
    · ext y; simp [f_1]
    · simp [f_12]
  have hf1_pos : ∀ u ∈ I, ∀ t ∈ I, 0 < f_1 u t := fun _ _ t ht => by
    dsimp [f_1]; linarith [ht.2]
  have hf12_neg : ∀ u ∈ I, ∀ t ∈ I, f_12 u t < 0 := fun _ _ _ _ => by norm_num [f_12]
  have hf1_lsub : LogSubmodularOn f_1 I I := by
    refine ⟨fun u hu t ht => (hf1_pos u hu t ht).le, ?_⟩
    intro _ _ _ _ _ y₁ y₂ _ _ _
    dsimp [f_1]; nlinarith
  have hf12_lsub : LogSubmodularOn (fun u t => - f_12 u t) I I := by
    refine ⟨fun _ _ _ _ => by norm_num [f_12], ?_⟩
    intro _ _ _ _ _ _ _ _ _ _
    norm_num [f_12]
  have h_coeff : bellmanContractionCoeff p volume D ≤ 1 / 200 := by
    unfold bellmanContractionCoeff SearchParams.kappa D
    dsimp [p, lo, hi]
    rw [Real.volume_real_Icc]
    norm_num
  have hW_lt : ∀ x ∈ D, W x < 1 := fun x hx => by
    have h_le : W x ≤ bellmanContractionCoeff p volume D * 25 :=
      bellmanValue_le_bound (p := p) (μ := volume) (M_f := 25) hlo hf_cont (by norm_num)
        (fun u hu v hv => by dsimp [f]; nlinarith [hu.1, hu.2, hv.1, hv.2]) hx
    have : bellmanContractionCoeff p volume D * 25 ≤ (1 / 200) * 25 :=
      mul_le_mul_of_nonneg_right h_coeff (by norm_num)
    linarith
  have hS_pos : ∀ x ∈ D, ∀ y ∈ D, 0 < surplus f W x y := fun x hx y hy => by
    have hf_ge : 16 ≤ f x y := by dsimp [f]; nlinarith [hx.1, hx.2, hy.1, hy.2]
    change 0 < f x y - W x - W y
    linarith [hW_lt x hx, hW_lt y hy]
  have hzero : ∀ u ∈ I, volume {z ∈ D | surplus f W u z = 0} = 0 := fun u hu => by
    have h_emp : {z ∈ D | surplus f W u z = 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzD
      exact (hS_pos u (Set.Ioo_subset_Icc_self hu) z hzD).ne'
    rw [h_emp, measure_empty]
  have h_env : ∀ x ∈ I, HasDerivAt W
      ((rho p * ∫ y in matchingSection (matchingSet f W) x ∩ D, f_1 x y ∂volume) /
        (2 * p.r + rho p * (volume (matchingSection (matchingSet f W) x ∩ D)).toReal)) x :=
    fun x hx => bellman_hasDerivAt_rho hf_cont hf1_cont hf_deriv hW_cont hW_bell hx (hzero x hx)
  have h_qc := surplus_quasiconcave_of_logSubmodular hlo hf_sym hf_cont hf1_cont hf12_cont
    hf_deriv hf1_deriv hf1_pos hf12_neg hf1_lsub hf12_lsub hW_cont hW_bell hzero
  have hNAM := nam_of_logSubmodular hlo hf_sym hf_pos hf_cont hf1_cont hf12_cont
    hf_deriv hf1_deriv hf1_pos hf12_neg hf1_lsub hf12_lsub hW_cont hW_bell hzero
  exact ⟨W, hW_cont, hW_bell, h_env, h_qc, hNAM.1, hNAM.2.1, hNAM.2.2.1, hNAM.2.2.2.1⟩

end ShimerSmithAssortativeSearch

