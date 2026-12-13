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
          else if x < t ∧ t < x then - f_12 s t else 0) = 0 := by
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
    · by_cases h2 : p.1 < p.2 ∧ p.2 < x <;> simp [h1, h2, hbd, le_max_right]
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
  have hK : LogSupermodular K := by
    intro a₁ a₂ ha b₁ b₂ hb
    exact hf12_lspm.2 a₁.2 a₂.2 ha b₁.2 b₂.2 hb
  have hK_pos : ∀ a b : I, 0 < K a b := fun a b => hf12_pos a.1 a.2 b.1 b.2
  set xI : I := ⟨x, hx⟩
  let h_sub : I → ℝ := fun t => Function.update (crossingKernel μ M₀ x) x (-1) t.1
  have hh_sub : SingleCrossingUp h_sub := by
    refine ⟨xI, fun t ht => ?_, fun t ht => ?_⟩
    · dsimp [h_sub]
      rcases eq_or_lt_of_le ht with rfl | htx
      · dsimp [xI]; rw [Function.update_self]; norm_num
      · have hne : t.1 ≠ x := ne_of_lt htx
        rw [Function.update_of_ne hne]
        unfold crossingKernel
        have h1 : ¬ x < t.1 := not_lt.2 htx.le
        rw [if_neg h1, if_pos htx]
        exact neg_nonpos.2 ENNReal.toReal_nonneg
    · dsimp [h_sub]
      have hxt : x < t.1 := ht
      rw [Function.update_of_ne hxt.ne']
      unfold crossingKernel
      rw [if_pos hxt]
      exact ENNReal.toReal_nonneg
  set ν₀ : Measure I := (volume.restrict I).comap Subtype.val
  set ν : Measure I := ν₀ + ENNReal.ofReal c • Measure.dirac xI
  have hν₀_fin : ν₀ Set.univ < ⊤ := by
    dsimp [ν₀]
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.2 hs) _
      MeasurableSet.univ]
    simpa [Measure.restrict_apply_univ] using (volume_Ioo_lt_top (lo := lo) (hi := hi))
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by
      dsimp [ν]
      simp only [Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.2 ⟨hν₀_fin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by simp)⟩⟩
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
  have h_comap_eq : ∀ u ∈ I,
      ∫ t : I, K ⟨u, ‹_›⟩ t * h_sub t ∂ν₀ =
        ∫ t in I, f_12 u t * crossingKernel μ M₀ x t ∂volume := by
    intro u hu
    calc
      ∫ t : I, K ⟨u, hu⟩ t * h_sub t ∂ν₀
          = ∫ t in I, f_12 u t * Function.update (crossingKernel μ M₀ x) x (-1) t ∂volume :=
        integral_subtype_comap measurableSet_Ioo
          (fun t => f_12 u t * Function.update (crossingKernel μ M₀ x) x (-1) t)
      _ = ∫ t in I, f_12 u t * crossingKernel μ M₀ x t ∂volume := h_upd_eq u hu
  have h_dirac_eq : ∀ u ∈ I,
      ∫ t : I, K ⟨u, ‹_›⟩ t * h_sub t ∂(ENNReal.ofReal c • Measure.dirac xI) = - (c * f_12 u x) := by
    intro u hu
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc_nonneg]
    dsimp [K, h_sub, xI]
    rw [Function.update_self]
    ring
  have h_int_ν : ∀ a : I, Integrable (fun t : I => K a t * h_sub t) ν := by
    intro a
    have hf12_a_cont : Continuous (fun t : I => f_12 a.1 t.1) :=
      continuousOn_iff_continuous_restrict.1
        ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self a.2)).mono
          Set.Ioo_subset_Icc_self)
    have hh_meas : Measurable h_sub :=
      ((measurable_crossingKernel μ M₀ x hM₀).update).comp measurable_subtype_coe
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
        · rw [htx, Function.update_self]; simp [le_max_right]
        · rw [Function.update_of_ne htx]
          unfold crossingKernel
          by_cases h1 : x < t.1
          · simp only [h1, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
          · have h2 : t.1 < x := lt_of_le_of_ne (not_lt.1 h1) htx
            rw [if_neg h1, if_pos h2, norm_neg, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul hbd1 hbd2 (norm_nonneg _) (le_max_right _ _)
    exact ⟨h_meas, @HasFiniteIntegral.of_bounded _ _ _ _ _ hν_fin _ B (Eventually.of_forall h_bdd)⟩
  have h_sum_eq : ∀ u ∈ I,
      ∫ t : I, K ⟨u, ‹_›⟩ t * h_sub t ∂ν =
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
    rw [mul_assoc, div_mul_div_comm, div_le_div_iff₀ p.kappa_pos (mul_pos p.kappa_pos hf12_y₀x_pos)]
    have h1 : p.r * f_1 s x * (p.kappa * f_12 y₀ x) = p.r * p.kappa * (f_1 s x * f_12 y₀ x) := by
      ring
    have h2 : p.r * (f_1 y₀ x * f_12 s x) * p.kappa = p.r * p.kappa * (f_1 y₀ x * f_12 s x) := by
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hrat (mul_nonneg p.hr.le p.kappa_pos.le)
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
  have hK : LogSupermodular K := by
    intro a₁ a₂ ha b₁ b₂ hb
    have h_lsub := hf12_lsub.2 a₁.2 a₂.2 ha (OrderDual.ofDual b₂).2 (OrderDual.ofDual b₁).2 hb
    simpa [K] using h_lsub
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
        unfold crossingKernel
        rw [if_pos hlt, neg_nonpos]
        exact ENNReal.toReal_nonneg
    · dsimp [h_sub]
      have htx : (OrderDual.ofDual t).1 < x := ht
      rw [Function.update_of_ne htx.ne]
      unfold crossingKernel
      have h1 : ¬ x < (OrderDual.ofDual t).1 := not_lt.2 htx.le
      rw [if_neg h1, if_pos htx, neg_neg]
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
    simpa [Measure.restrict_apply_univ] using (volume_Ioo_lt_top (lo := lo) (hi := hi))
  have hν₀_fin : ν₀ Set.univ < ⊤ := by
    simpa [ν₀, Measure.map_apply e.measurable MeasurableSet.univ] using hν₀I_fin
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by
      dsimp [ν]
      simp only [Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.2 ⟨hν₀_fin, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by simp)⟩⟩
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
  have h_map_eq : ∀ u ∈ I,
      ∫ t : Iᵒᵈ, K ⟨u, ‹_›⟩ t * h_sub t ∂ν₀ =
        ∫ t in I, (-f_12 u t) * (-crossingKernel μ M₀ x t) ∂volume := by
    intro u hu
    have h_meas_fn : AEStronglyMeasurable (fun t : Iᵒᵈ => K ⟨u, hu⟩ t * h_sub t) ν₀ := by
      have hf12_u_cont : Continuous (fun t : Iᵒᵈ => -f_12 u (OrderDual.ofDual t).1) :=
        continuousOn_iff_continuous_restrict.1
          ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self hu)).neg.mono
            Set.Ioo_subset_Icc_self)
      have hh_meas : Measurable h_sub :=
        ((measurable_crossingKernel μ M₀ x hM₀).neg.update).comp measurable_subtype_coe
      exact (hf12_u_cont.measurable.mul hh_meas).aestronglyMeasurable
    rw [MeasureTheory.integral_map e.measurable.aemeasurable h_meas_fn]
    have h_comap := integral_subtype_comap measurableSet_Ioo
      (fun t => (-f_12 u t) * Function.update (fun v => -crossingKernel μ M₀ x v) x (-1) t)
    calc
      ∫ x_1 : I, K ⟨u, hu⟩ (e x_1) * h_sub (e x_1) ∂ν₀I
          = ∫ t in I, (-f_12 u t) * Function.update (fun v => -crossingKernel μ M₀ x v) x (-1) t ∂volume := h_comap
      _ = ∫ t in I, (-f_12 u t) * (-crossingKernel μ M₀ x t) ∂volume := h_upd_eq u hu
  have h_dirac_eq : ∀ u ∈ I,
      ∫ t : Iᵒᵈ, K ⟨u, ‹_›⟩ t * h_sub t ∂(ENNReal.ofReal c • Measure.dirac (OrderDual.toDual xI)) =
        - (c * (-f_12 u x)) := by
    intro u hu
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc_nonneg]
    dsimp [K, h_sub, xI]
    rw [Function.update_self]
    ring
  have h_int_ν : ∀ a : I, Integrable (fun t : Iᵒᵈ => K a t * h_sub t) ν := by
    intro a
    have hf12_a_cont : Continuous (fun t : Iᵒᵈ => -f_12 a.1 (OrderDual.ofDual t).1) :=
      continuousOn_iff_continuous_restrict.1
        ((continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self a.2)).neg.mono
          Set.Ioo_subset_Icc_self)
    have hh_meas : Measurable h_sub :=
      ((measurable_crossingKernel μ M₀ x hM₀).neg.update).comp measurable_subtype_coe
    have h_meas : AEStronglyMeasurable (fun t : Iᵒᵈ => K a t * h_sub t) ν :=
      (hf12_a_cont.measurable.mul hh_meas).aestronglyMeasurable
    obtain ⟨C₁₂, hC₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_uncurry_fst hf12_cont (Set.Ioo_subset_Icc_self a.2))
    set B : ℝ := max C₁₂ 0 * (max (μ.real M₀) 1)
    have h_bdd : ∀ t : Iᵒᵈ, ‖K a t * h_sub t‖ ≤ B := by
      intro t
      have hbd1 : ‖K a t‖ ≤ max C₁₂ 0 := by
        simpa [K] using (hC₁₂ (OrderDual.ofDual t).1
          (Set.Ioo_subset_Icc_self (OrderDual.ofDual t).2)).trans (le_max_left _ _)
      have hbd2 : ‖h_sub t‖ ≤ max (μ.real M₀) 1 := by
        dsimp [h_sub]
        by_cases htx : (OrderDual.ofDual t).1 = x
        · rw [htx, Function.update_self]; simp [le_max_right]
        · rw [Function.update_of_ne htx]
          unfold crossingKernel
          by_cases h1 : x < (OrderDual.ofDual t).1
          · rw [if_pos h1, norm_neg, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
          · have h2 : (OrderDual.ofDual t).1 < x := lt_of_le_of_ne (not_lt.1 h1) htx
            rw [if_neg h1, if_pos h2, neg_neg, Real.norm_eq_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
            exact (measureReal_mono Set.inter_subset_left hM₀).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul hbd1 hbd2 (norm_nonneg _) (le_max_right _ _)
    exact ⟨h_meas, @HasFiniteIntegral.of_bounded _ _ _ _ _ hν_fin _ B (Eventually.of_forall h_bdd)⟩
  have h_sum_eq : ∀ u ∈ I,
      ∫ t : Iᵒᵈ, K ⟨u, ‹_›⟩ t * h_sub t ∂ν =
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
      dsimp [c]; field_simp [hf12_y₀x_pos.ne']
    rw [hmul, ← hflip y₀, ← hfub_y₀, div_mul_eq_mul_div, div_le_iff₀ p.kappa_pos]
    linarith
  have hcross := lsub_crossing_integral_ge μ hc_nonneg hMy₀_fin hf12_cont hf12_neg hf12_lsub
    hx hy₀ hs hy₀s hc_eq
  rw [← hflip s, ← hfub_s] at hcross
  have hrat := lsub_cross_deriv_ratio hf1_lsub hf1_deriv hy₀ hs hx hy₀s
  have h_key : (p.r / p.kappa) * f_1 s x ≤ c * (-f_12 s x) := by
    dsimp [c]
    rw [mul_assoc, div_mul_div_comm, div_le_div_iff₀ p.kappa_pos (mul_pos p.kappa_pos hf12_y₀x_pos)]
    have h1 : p.r * f_1 s x * (p.kappa * (-f_12 y₀ x)) = p.r * p.kappa * ((-f_12 y₀ x) * f_1 s x) := by
      ring
    have h2 : p.r * (f_1 y₀ x * (-f_12 s x)) * p.kappa = p.r * p.kappa * (f_1 y₀ x * (-f_12 s x)) := by
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hrat (mul_nonneg p.hr.le p.kappa_pos.le)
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
          h0.min tendsto_const_nhds
    · refine ⟨fun n => max (t - (t - lo) / ((n : ℝ) + 2)) ((lo + t) / 2), fun n => ?_, ?_⟩
      · have hn : (0 : ℝ) < n + 2 := by positivity
        exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
          max_lt (by linarith [div_pos (sub_pos.2 ht_lo) hn, ht.2]) (by linarith [ht.2])⟩
      · have h0 : Tendsto (fun n : ℕ => t - (t - lo) / ((n : ℝ) + 2)) atTop (𝓝 t) := by
          simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := t - lo)).div_atTop h_den)
        simpa [max_eq_left (by linarith : (lo + t) / 2 ≤ t)] using
          h0.max tendsto_const_nhds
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
  have hg'_cont : ContinuousOn g' I :=
    (continuousOn_uncurry_fst (hf1_cont.comp continuous_swap.continuousOn
      fun _ h => ⟨h.2, h.1⟩) (Set.Ioo_subset_Icc_self hx)).mono Set.Ioo_subset_Icc_self |>.sub
      (bellmanDerivExpr_continuousOn hf_cont hf1_cont hW_cont hzero)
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
        ⟨(z_cut + x) / 2, ⟨by linarith, by linarith⟩,
          hf12_pos y₀ hy₀_Ioo _ ⟨by linarith, by linarith⟩⟩
    linarith
  set c₀ : ℝ := f_1 y₀ x - f_1 y₀ z_cut
  have h_diff_uc : UniformContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x - f_1 q.1 q.2)
      (D ×ˢ Set.Icc lo z_cut) := by
    refine (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
    have h1 : ContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x) (D ×ˢ Set.Icc lo z_cut) :=
      (continuousOn_uncurry_fst (hf1_cont.comp continuous_swap.continuousOn
        fun _ h => ⟨h.2, h.1⟩) (Set.Ioo_subset_Icc_self hx)).comp
        continuousOn_fst (fun _ h => h.1)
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
    change ∫ z in Ms, ψ z ∂μ =
      ∫ z in My₀', ψ z ∂μ + ∫ z in A', ψ z ∂μ - ∫ z in B', ψ z ∂μ
    rw [h1, h2, h3, h4, h_pt,
      integral_sub ((h_psi_int.indicator hMy₀'_meas).add (h_psi_int.indicator hA'_meas))
        (h_psi_int.indicator hB'_meas),
      integral_add (h_psi_int.indicator hMy₀'_meas) (h_psi_int.indicator hA'_meas)]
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
              rw [hg'_y₀, Real.dist_zero_right, Real.norm_eq_abs] at hg_lt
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
        exact div_pos (by linarith [hzA.1.1]) (sub_pos.2 hy₀'_lt_s_star)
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
      rw [h_lhs_eq, intervalIntegral.integral_mul_left, h_rhs_eq] at h_int_cmp
      linarith
  have h_A'_int : ∫ z in A', (f_1 s_star x - f_1 s_star z) ∂μ ≤
      (2 * g' s_star) * μ.real A' := by
    have h_sub_Icc : A' ⊆ D := Set.sdiff_subset.trans Set.inter_subset_right
    have h_const_fin : μ A' ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono h_sub_Icc) measure_Icc_lt_top).ne
    have h_mono := setIntegral_mono_on (h_psi_int.mono_set h_sub_Icc)
      (integrableOn_const h_const_fin (by simp)) hA'_meas h_A'_bound
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h_mono
  have h_A'_meas_lt : 2 * p.kappa * μ.real A' < p.r := by
    have hsd_tri : A' ⊆ symmDiff Ms My₀ ∪ symmDiff My₀ My₀' := fun z hz => by
      by_cases hzy : z ∈ My₀
      · exact Or.inr (Or.inr ⟨hzy, hz.2⟩)
      · exact Or.inl (Or.inl ⟨hz.1, hzy⟩)
    have h_sd_s : μ.real (symmDiff Ms My₀) < p.r / (4 * p.kappa) := by
      have h_dist : dist s_star y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs_star_δ.1)]
        linarith [hs_star_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hs_star_Ioo) h_dist
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using h_lt
    have h_sd_y : μ.real (symmDiff My₀ My₀') < p.r / (4 * p.kappa) := by
      have h_eq : symmDiff My₀ My₀' = symmDiff My₀' My₀ := symmDiff_comm _ _
      have h_dist : dist y₀' y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy₀'_δ.1)]
        linarith [hy₀'_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hy₀'_Ioo) h_dist
      rw [h_eq]
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using h_lt
    have h_sub_real : μ.real A' ≤ μ.real (symmDiff Ms My₀) + μ.real (symmDiff My₀ My₀') :=
      (measureReal_mono hsd_tri).trans (measureReal_union_le _ _)
    have h_sum_lt : μ.real A' < p.r / (2 * p.kappa) := by
      have hk : 0 < p.kappa := p.kappa_pos
      have : p.r / (4 * p.kappa) + p.r / (4 * p.kappa) = p.r / (2 * p.kappa) := by
        field_simp [hk.ne']; ring
      linarith
    rw [mul_assoc, ← lt_div_iff₀' (mul_pos (by norm_num) p.kappa_pos)]
    simpa [div_div] using h_sum_lt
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
  intro y₁ hy₁ y₂ hy₂ hy₁₂ z hz
  exact ⟨(min_le_iff.2 (Or.inl le_rfl) |>.trans' (min_le_min hy₁.1 hy₂.1)).trans
      (hqc x hx y₁ hy₁.2 y₂ hy₂.2 z hz),
    Set.Icc_subset_Icc hy₁.2.1 hy₂.2.2 hz⟩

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
    constructor <;> intro ⟨hzS, hzD⟩
    · refine ⟨?_, hzD⟩
      have h_dist : dist (t, z) (y₀, z) < δ_uc := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
        have : |t - y₀| < δ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact this.trans hδ_lt_uc
      have h_diff := hδ_uc (t, z) ⟨htD, hzD⟩ (y₀, z) ⟨hy₀D, hzD⟩ h_dist
      rw [Real.dist_eq] at h_diff
      have h_abs := hz_min hzD
      dsimp [ε₀] at h_diff h_abs
      rcases lt_or_gt_of_ne (hno_z z hzD) with hneg | hpos
      · have : |surplus f W y₀ z| = - surplus f W y₀ z := abs_of_neg hneg
        linarith [(abs_lt.1 h_diff).2]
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
      have h_pos_y₀ : surplus f W y₀ z ≥ ε₀ := by
        rwa [abs_of_nonneg hzS] at h_abs
      linarith [(abs_lt.1 h_diff).1]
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
      eq_div_iff p.kappa_pos.ne']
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
      rw [mul_assoc, div_mul_div_comm, div_lt_div_iff₀ p.kappa_pos
        (mul_pos p.kappa_pos hf12_tx_pos)]
      have h1 : p.r * f_1 y₀ x * (p.kappa * f_12 t x) = p.r * p.kappa * (f_12 t x * f_1 y₀ x) := by
        ring
      have h2 : p.r * (f_1 t x * f_12 y₀ x) * p.kappa = p.r * p.kappa * (f_12 y₀ x * f_1 t x) := by
        ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left h_mul (mul_pos p.hr p.kappa_pos)
    linarith
  · have ht_I : t ∈ I := hIoo_sub_I t ⟨(by linarith : y₀ - δ < t), ht.2⟩
    have hMt := hM_const t ⟨(by linarith : y₀ - δ < t), ht.2⟩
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
      rw [mul_assoc, div_mul_div_comm, div_lt_div_iff₀ p.kappa_pos
        (mul_pos p.kappa_pos hf12_yx_pos)]
      have h1 : p.r * f_1 t x * (p.kappa * f_12 y₀ x) = p.r * p.kappa * (f_12 y₀ x * f_1 t x) := by
        ring
      have h2 : p.r * (f_1 y₀ x * f_12 t x) * p.kappa = p.r * p.kappa * (f_12 t x * f_1 y₀ x) := by
        ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left h_mul (mul_pos p.hr p.kappa_pos)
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
    dsimp [g']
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
  have hg'_cont : ContinuousOn g' I :=
    (continuousOn_uncurry_fst (hf1_cont.comp continuous_swap.continuousOn
      fun _ h => ⟨h.2, h.1⟩) (Set.Ioo_subset_Icc_self hx)).mono Set.Ioo_subset_Icc_self |>.sub
      (bellmanDerivExpr_continuousOn hf_cont hf1_cont hW_cont hzero)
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
        ⟨(x + z_cut) / 2, ⟨by linarith, by linarith⟩,
          neg_pos.2 (hf12_neg y₀ hy₀_Ioo _ ⟨by linarith, by linarith⟩)⟩
    linarith
  set c₀ : ℝ := f_1 y₀ x - f_1 y₀ z_cut
  have h_diff_uc : UniformContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x - f_1 q.1 q.2)
      (D ×ˢ Set.Icc z_cut hi) := by
    refine (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
    have h1 : ContinuousOn (fun q : ℝ × ℝ => f_1 q.1 x) (D ×ˢ Set.Icc z_cut hi) :=
      (continuousOn_uncurry_fst (hf1_cont.comp continuous_swap.continuousOn
        fun _ h => ⟨h.2, h.1⟩) (Set.Ioo_subset_Icc_self hx)).comp
        continuousOn_fst (fun _ h => h.1)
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
    change ∫ z in Ms, ψ z ∂μ =
      ∫ z in My₀', ψ z ∂μ + ∫ z in A', ψ z ∂μ - ∫ z in B', ψ z ∂μ
    rw [h1, h2, h3, h4, h_pt,
      integral_sub ((h_psi_int.indicator hMy₀'_meas).add (h_psi_int.indicator hA'_meas))
        (h_psi_int.indicator hB'_meas),
      integral_add (h_psi_int.indicator hMy₀'_meas) (h_psi_int.indicator hA'_meas)]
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
    rw [sub_nonneg, ← neg_nonneg]
    have h_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo
      (Set.Ioo_subset_Icc_self hx) hzD hxz.le
    have h_le0 : f_1 s_star z - f_1 s_star x ≤ 0 := by
      rw [h_eq, intervalIntegral.integral_of_le hxz.le]
      exact setIntegral_nonpos measurableSet_Ioc fun t ht =>
        hf12_nonpos_I_D s_star hs_star_Ioo t ⟨hx.1.le.trans ht.1.le, ht.2.trans hzD.2⟩
    linarith
  have h_A'_bound : ∀ z ∈ A', f_1 s_star x - f_1 s_star z ≤ 2 * g' s_star := by
    intro z hzA
    have hzD : z ∈ D := hzA.1.2
    by_cases hzx : z ≤ x
    · have hle0 : f_1 s_star x - f_1 s_star z ≤ 0 := by
        rw [sub_nonpos, ← neg_nonneg]
        have h_eq := f1_sub_eq_intervalIntegral hf1_cont hf12_cont hf1_deriv hs_star_Ioo
          hzD (Set.Ioo_subset_Icc_self hx) hzx
        have h_pos : 0 ≤ - (f_1 s_star x - f_1 s_star z) := by
          rw [h_eq, intervalIntegral.integral_of_le hzx, ← integral_neg]
          exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
            neg_nonneg.2 (hf12_nonpos_I_D s_star hs_star_Ioo t ⟨hzD.1.trans ht.1.le, ht.2.trans hx.2.le⟩)
        linarith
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
              rw [hg'_y₀, Real.dist_zero_right, Real.norm_eq_abs] at hg_lt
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
        exact div_pos (by linarith [hzA.1.1]) (sub_pos.2 hy₀'_lt_s_star)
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
      rw [intervalIntegral.integral_neg, h_lhs_eq, intervalIntegral.integral_mul_left,
        intervalIntegral.integral_neg, h_rhs_eq] at h_int_cmp
      linarith
  have h_A'_int : ∫ z in A', (f_1 s_star x - f_1 s_star z) ∂μ ≤
      (2 * g' s_star) * μ.real A' := by
    have h_sub_Icc : A' ⊆ D := Set.sdiff_subset.trans Set.inter_subset_right
    have h_const_fin : μ A' ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono h_sub_Icc) measure_Icc_lt_top).ne
    have h_mono := setIntegral_mono_on (h_psi_int.mono_set h_sub_Icc)
      (integrableOn_const h_const_fin (by simp)) hA'_meas h_A'_bound
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h_mono
  have h_A'_meas_lt : 2 * p.kappa * μ.real A' < p.r := by
    have hsd_tri : A' ⊆ symmDiff Ms My₀ ∪ symmDiff My₀ My₀' := fun z hz => by
      by_cases hzy : z ∈ My₀
      · exact Or.inr (Or.inr ⟨hzy, hz.2⟩)
      · exact Or.inl (Or.inl ⟨hz.1, hzy⟩)
    have h_sd_s : μ.real (symmDiff Ms My₀) < p.r / (4 * p.kappa) := by
      have h_dist : dist s_star y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs_star_δ.1)]
        linarith [hs_star_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hs_star_Ioo) h_dist
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using h_lt
    have h_sd_y : μ.real (symmDiff My₀ My₀') < p.r / (4 * p.kappa) := by
      have h_eq : symmDiff My₀ My₀' = symmDiff My₀' My₀ := symmDiff_comm _ _
      have h_dist : dist y₀' y₀ < δ₃ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy₀'_δ.1)]
        linarith [hy₀'_δ.2, hδ_lt₃]
      have h_lt := hδ₃ (Set.Ioo_subset_Icc_self hy₀'_Ioo) h_dist
      rw [h_eq]
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using h_lt
    have h_sub_real : μ.real A' ≤ μ.real (symmDiff Ms My₀) + μ.real (symmDiff My₀ My₀') :=
      (measureReal_mono hsd_tri).trans (measureReal_union_le _ _)
    have h_sum_lt : μ.real A' < p.r / (2 * p.kappa) := by
      have hk : 0 < p.kappa := p.kappa_pos
      have : p.r / (4 * p.kappa) + p.r / (4 * p.kappa) = p.r / (2 * p.kappa) := by
        field_simp [hk.ne']; ring
      linarith
    rw [mul_assoc, ← lt_div_iff₀' (mul_pos (by norm_num) p.kappa_pos)]
    simpa [div_div] using h_sum_lt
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
  intro y₁ hy₁ y₂ hy₂ hy₁₂ z hz
  exact ⟨(min_le_iff.2 (Or.inl le_rfl) |>.trans' (min_le_min hy₁.1 hy₂.1)).trans
      (hqc x hx y₁ hy₁.2 y₂ hy₂.2 z hz),
    Set.Icc_subset_Icc hy₁.2.1 hy₂.2.2 hz⟩

end ShimerSmithAssortativeSearch
