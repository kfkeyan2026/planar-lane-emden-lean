import NonlinearWholeHalfPlaneComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine compact H2 functions supply every input in the L4 chain rule.
The only pointwise bounds required concern the scalar nonlinearity itself. -/
theorem whole_halfPlane_composition_W22_uniform {K:Set E} (hK:IsCompact K) :
    ∃L:ℝ,0 ≤ L ∧
      ∀{F:ℝ→ℝ} {u:E→ℝ},ContDiff ℝ 2 F → ContDiffOn ℝ 2 u ProjectionBoundaryRegularity.UpperHalfPlane →
      ∀w:DeGiorgi.MemW1pWitness 2 u ProjectionBoundaryRegularity.UpperHalfPlane,
      ∀wd:∀i:Fin 2,DeGiorgi.MemW1pWitness 2 (fun x=>w.weakGrad x i) ProjectionBoundaryRegularity.UpperHalfPlane,
      u =ᵐ[volume.restrict ProjectionBoundaryRegularity.UpperHalfPlane] K.indicator u →
      ∀K₀ K₁ K₂:ℝ,0 ≤ K₀ → 0 ≤ K₁ → 0 ≤ K₂ →
      (∀x∈ProjectionBoundaryRegularity.UpperHalfPlane,|F (u x)| ≤ K₀*|u x| ∧ |deriv F (u x)| ≤ K₁ ∧ |deriv (deriv F) (u x)| ≤ K₂) →
      HasActualW22Bound (fun x=>F (u x)) ProjectionBoundaryRegularity.UpperHalfPlane
        (K₀*w22Size w wd+24*K₁*w22Size w wd+4*K₂*(L*w22Size w wd)^2) := by
  obtain ⟨L,hL,hgrad⟩:=halfPlane_compact_classical_gradient_L4_uniform hK
  refine ⟨L,hL,?_⟩
  intro F u hF hu w wd hs K₀ K₁ K₂ hK₀ hK₁ hK₂ hscalar
  have hHP:IsOpen ProjectionBoundaryRegularity.UpperHalfPlane := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨hD4,hD4b⟩:=hgrad (hu.of_le (by norm_num)) w wd hs
  obtain ⟨hD2,heD2⟩:=classical_fderiv_Lp_of_weakGrad hHP (hu.of_le (by norm_num)) w w.weakGrad_memLp
  obtain ⟨hH,hHb⟩:=classical_hessian_memLp_of_w22 hHP hu w wd
  have hD2b:lpNorm (fderiv ℝ u) 2 (volume.restrict ProjectionBoundaryRegularity.UpperHalfPlane) ≤ 2*w22Size w wd := by
    rw [heD2,←toReal_eLpNorm w.weakGrad_memLp.aestronglyMeasurable]
    have hh:=gradient_norm_toReal_le_components (by norm_num : (1:ℝ≥0∞) ≤ 2) w.weakGrad_component_memLp
    have h0: l2Size ProjectionBoundaryRegularity.UpperHalfPlane (fun x=>w.weakGrad x 0) ≤ w22Size w wd :=
      (w12Size_partial_le w 0).trans (w22Size_first_le w wd)
    have h1: l2Size ProjectionBoundaryRegularity.UpperHalfPlane (fun x=>w.weakGrad x 1) ≤ w22Size w wd :=
      (w12Size_partial_le w 1).trans (w22Size_first_le w wd)
    change (eLpNorm w.weakGrad 2 (volume.restrict ProjectionBoundaryRegularity.UpperHalfPlane)).toReal ≤ _
    change (eLpNorm w.weakGrad 2 (volume.restrict ProjectionBoundaryRegularity.UpperHalfPlane)).toReal ≤
      l2Size ProjectionBoundaryRegularity.UpperHalfPlane (fun x=>w.weakGrad x 0)+l2Size ProjectionBoundaryRegularity.UpperHalfPlane (fun x=>w.weakGrad x 1) at hh
    linarith
  have hU:lpNorm u 2 (volume.restrict ProjectionBoundaryRegularity.UpperHalfPlane) ≤ w22Size w wd := by
    rw [←toReal_eLpNorm w.memLp.aestronglyMeasurable]
    change l2Size ProjectionBoundaryRegularity.UpperHalfPlane u ≤ w22Size w wd
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>l2Size_nonneg _ _)).trans
      (w22Size_first_le w wd)
  obtain ⟨v,vd,hvb⟩:=scalar_composition_W22_of_L4_linear_value hHP hF hu
    hK₀ hK₁ hK₂ hscalar w.memLp hD2 hD4 hH
  refine ⟨v,vd,hvb.trans ?_⟩
  calc
    _ ≤ K₀*w22Size w wd+4*K₁*(2*w22Size w wd)+
      4*K₁*(4*w22Size w wd)+4*K₂*(L*w22Size w wd)^2 := by
      gcongr
      exact lpNorm_nonneg
    _ = _ := by ring

end RadialPower.Residual.Spatial
