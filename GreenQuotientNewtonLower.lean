import PdeEnergyActualPotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace PlanarPDE.GreenQuotient
open RadialPower.SignedGreen RadialPower.SharpSchauder RadialPower.ProjectionWeak
  RadialPower.ProjectedLinear PlanarPDE.EnergyGrowth
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A compact interior nonnegative source gives a genuine logarithmic
lower barrier for its Dirichlet solution. The boundary separation is
geometric, and no potential comparison is an input. -/
theorem weak_dirichlet_ge_logarithmic_potential {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    {f u : E → ℝ} (hfi : IntegrableOn f Ω)
    (hfM : ∀ᵐ y ∂volume.restrict Ω, |f y| ≤ M)
    (hfpos : ∀ y ∈ Ω, 0 ≤ f y)
    (hsep : ∀ x ∈ frontier Ω, ∀ y ∈ Ω, f y ≠ 0 → D ≤ ‖x-y‖)
    (hP : IsH01Poisson Ω f u) (hu : ContDiffOn ℝ 1 u Ω)
    (huc : ContinuousOn u (closure Ω)) (huz : EqOn u (fun _ => 0) (frontier Ω)) :
    ∀ x ∈ closure Ω,
      IntegrableOn (fun y => (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) Ω ∧
      (∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) ≤ u x := by
  obtain ⟨R,hR,hΩR⟩ := hb.subset_closedBall_lt 0 (0 : E)
  have hclR : closure Ω ⊆ closedBall (0 : E) R := closure_minimal hΩR isClosed_closedBall
  let g := Ω.indicator f
  have hg : Integrable g := (integrable_indicator_iff hΩ.measurableSet).mpr hfi
  have hgs : ∀ᵐ y ∂volume, y ∉ closedBall (0 : E) R → g y = 0 :=
    Eventually.of_forall fun y hy => indicator_of_notMem (fun h => hy (hΩR h)) f
  have hgb : ∀ᵐ y ∂volume, |g y| ≤ M := by
    have he := (ae_restrict_iff' hΩ.measurableSet).mp hfM
    filter_upwards [he] with y hy
    by_cases hym : y ∈ Ω
    · simpa only [g,indicator_of_mem hym] using hy hym
    · simpa only [g,indicator_of_notMem hym,abs_zero] using hM
  obtain ⟨_,_,hnew⟩ := domain_bounded_newton_C1_holder hΩ hR hΩR
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨N,hN,hNe,_,_,_⟩ := hnew f hfi.aestronglyMeasurable M hM hfM
  have hPg : IsH01Poisson Ω g u := isH01Poisson_source_congr hΩ hP (by
    intro x hx
    simp only [g,indicator_of_mem hx])
  have hH := newton_remainder_harmonic hΩ hb hR hΩR hg hgs hN hNe hPg hu
  have hlog (x : E) :
      IntegrableOn (fun y => f y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖)) Ω ∧
      newtonPotential g x = ∫ y in Ω, f y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖) := by
    have hi := (newton_minus_common_lifting_eq (isCompact_closedBall (0 : E) R)
      (by norm_num : (0 : ℝ) < 1) hg hgs hgb x).1
    have he : (fun y => g y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖)) =
        Ω.indicator (fun y => f y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖)) := by
      funext y
      by_cases hym : y ∈ Ω
      · simp only [g,indicator_of_mem hym]
      · simp only [g,indicator_of_notMem hym,zero_mul]
    refine ⟨(integrable_indicator_iff hΩ.measurableSet).mp (he ▸ hi),?_⟩
    rw [newtonPotential,he,integral_indicator hΩ.measurableSet]
  let C := (Real.log D/(2*Real.pi))*(∫ y in Ω, f y)
  have hid (x : E) (hx : x ∈ closure Ω) :
      IntegrableOn (fun y => (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) Ω ∧
      (∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) = N x+C := by
    obtain ⟨hi,he⟩ := logarithmic_potential_identity hΩ.measurableSet hD hfi x (hlog x).1
    refine ⟨hi,?_⟩
    rw [he,hNe (hclR hx),(hlog x).2]
  have hfront (x : E) (hx : x ∈ frontier Ω) : -(u x-N x) ≤ -C := by
    have hn : (∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
      change (Real.log (D/‖x-y‖)/(2*Real.pi))*f y ≤ 0
      by_cases hfy : f y = 0
      · simp only [hfy,mul_zero,le_refl]
      · have hd := hsep x hx y hy hfy
        have hnorm : 0 < ‖x-y‖ := hD.trans_le hd
        have hl : Real.log (D/‖x-y‖) ≤ 0 :=
          Real.log_nonpos (div_nonneg hD.le hnorm.le) ((div_le_one hnorm).mpr hd)
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hl (by positivity))
          (hfpos y hy)
    rw [(hid x (frontier_subset_closure hx)).2] at hn
    rw [huz hx]
    linarith
  have hHneg : HarmonicOnNhd (-(fun x => u x-N x)) Ω := by
    intro x hx
    exact (hH x hx).neg
  have hbound := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hb.isCompact_closure (huc.sub hN.continuous.continuousOn).neg.upperSemicontinuousOn
    (fun x hx => (hHneg x (hΩ.interior_eq ▸ hx)).1)
    (fun x hx => le_of_eq ((hHneg x (hΩ.interior_eq ▸ hx)).2.eq_of_nhds).symm)
    hfront
  intro x hx
  refine ⟨(hid x hx).1,?_⟩
  rw [(hid x hx).2]
  have hh := hbound x hx
  change -(u x-N x) ≤ -C at hh
  linarith

end PlanarPDE.GreenQuotient
