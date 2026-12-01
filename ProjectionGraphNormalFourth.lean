import ProjectionGraphCommutatorHigher

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine original graph equation recovers two Sobolev orders of its
normal-normal derivative once the tangential derivative has gained three.
This is an inductive step; the final H4 endpoint derives all its inputs. -/
theorem graph_normal_gradient_memW2 {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wt : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 0) Ω)
    (wn : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 1) Ω)
    (hV : MemW2 (fun x => w.weakGrad x 1) Ω)
    (hwt : ∀ i : Fin 2, MemW2 (fun x => wt.weakGrad x i) Ω)
    {g : E → ℝ} (hg : MemW2 g Ω)
    (heq : ∀ φ, DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in Ω, g x*φ x) :
    ∀ i : Fin 2, MemW2 (fun x => wn.weakGrad x i) Ω := by
  have hVx := weak_mixed_partial_commute (w.isWeakGrad 1) (w.isWeakGrad 0) (wt.isWeakGrad 1)
  have hscalar : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω,
        (w.weakGrad x 0-deriv χ (x 0)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 0 1) +
        (-deriv χ (x 0)*w.weakGrad x 0+(1+deriv χ (x 0)^2)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 1 1)) = ∫ x in Ω, g x*φ x := by
    intro φ hφ hφc hφs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h := heq φ (compactC1_memH01_generic hΩ hφ1 hφc hφs)
      (compactC1SobolevWitness hΩ hφ1 hφc)
    refine (integral_congr_ae ?_).trans h
    filter_upwards [] with x
    rw [coefficientPlane_inner]
    obtain ⟨h₀,h₁⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (w.weakGrad x)
    simp only [graphCoefficientField,compactC1SobolevWitness,WithLp.ofLp_toLp,h₀,h₁]
  have ha3 : ContDiff ℝ 3 (deriv χ) := hχ.deriv'
  have ha1 : ContDiff ℝ 1 (deriv χ) := ha3.of_le (by norm_num)
  obtain ⟨hYY,hVy⟩ := graph_normal_weak_derivative hΩ ha1 hc.deriv
    (w.weakGrad_component_memLp 0) (w.weakGrad_component_memLp 1)
    (wt.weakGrad_component_memLp 0) (wt.weakGrad_component_memLp 1) hg.memW1p.1
    (wt.isWeakGrad 0) hVx (wt.isWeakGrad 1) hscalar
  have hYYW := graph_normal_formula_memW2 hΩ ha3 hc.deriv hg (hwt 0) hV (hwt 1)
  intro i
  fin_cases i
  · exact MemW2.congr_ae (hwt 1) (hVx.ae_eq hΩ (wn.isWeakGrad 0)
      ((wt.weakGrad_component_memLp 1).locallyIntegrable (by norm_num))
      ((wn.weakGrad_component_memLp 0).locallyIntegrable (by norm_num)))
  · exact MemW2.congr_ae hYYW (hVy.ae_eq hΩ (wn.isWeakGrad 1)
      (hYY.locallyIntegrable (by norm_num))
      ((wn.weakGrad_component_memLp 1).locallyIntegrable (by norm_num)))

end RadialPower.ProjectionBoundaryRegularity
