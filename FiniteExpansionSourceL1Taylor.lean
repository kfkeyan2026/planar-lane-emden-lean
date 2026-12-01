import FiniteExpansionSourceCurveTaylor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem squaredSource_curve_L1_remainder (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {γ : ℝ → SquaredProfileParameter} (hγ : ContDiffAt ℝ 4 γ 0) (hzero : γ 0=0)
    (he : ∀ r : Ioi (0:ℝ), (fun t => d.squaredSource (γ (-t)) r) =ᶠ[𝓝 0]
        (fun t => d.squaredSource (γ t) r))
    {Z : ℝ → ℝ} (hcZ : ContinuousOn Z (Ici 0))
    (hZ : ∀ r > 0, (1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0=Z r) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ ∈ Icc 0 δ,
      Integrable (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |d.squaredSource (γ (Real.sqrt ρ)) r-d.squaredSource 0 r-ρ*Z r|) positiveRadiusMeasure ∧
      (∫ r : Ioi (0:ℝ), radialSourceWeight r *
        |d.squaredSource (γ (Real.sqrt ρ)) r-d.squaredSource 0 r-ρ*Z r| ∂positiveRadiusMeasure) ≤ C*ρ^2 := by
  obtain ⟨δ,hδ,G,hGi,hG0,hb⟩ :=
    d.squaredSource_curve_quadratic_remainder hK hbase hη₀ hupper hγ hzero he
  have hI : 0 ≤ ∫ r, G r ∂positiveRadiusMeasure := integral_nonneg hG0
  refine ⟨δ,(∫ r, G r ∂positiveRadiusMeasure)+1,hδ,by linarith,?_⟩
  intro ρ hρ
  let e : Ioi (0:ℝ) → ℝ := fun r => radialSourceWeight r *
    |d.squaredSource (γ (Real.sqrt ρ)) r-d.squaredSource 0 r-ρ*Z r|
  have he0 (r : Ioi (0:ℝ)) : 0 ≤ e r :=
    mul_nonneg (radialSourceWeight_nonneg r.property.le) (abs_nonneg _)
  have hbound (r : Ioi (0:ℝ)) : e r ≤ G r*ρ^2 := by
    have hh := hb ρ hρ r
    rw [hZ r r.property] at hh
    exact hh
  have hec : Continuous e := by
    have hc : ContinuousOn (fun r => radialSourceWeight r *
        |d.squaredSource (γ (Real.sqrt ρ)) r-d.squaredSource 0 r-ρ*Z r|) (Ici 0) :=
      radialSourceWeight_continuous.continuousOn.mul
        (((d.squaredSource_continuousOn _).sub (d.squaredSource_continuousOn _)).sub
          (continuousOn_const.mul hcZ)).abs
    exact hc.comp_continuous continuous_subtype_val (fun r => (show 0 < (r:ℝ) from r.property).le)
  have hei : Integrable e positiveRadiusMeasure :=
    (hGi.mul_const (ρ^2)).mono' hec.aestronglyMeasurable
      (Eventually.of_forall (fun r => by simpa [Real.norm_eq_abs,abs_of_nonneg (he0 r)] using hbound r))
  refine ⟨hei,?_⟩
  have hh := integral_mono hei (hGi.mul_const (ρ^2)) hbound
  rw [integral_mul_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ))

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredSource_curve_L1_remainder
