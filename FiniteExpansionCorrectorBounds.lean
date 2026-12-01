import FiniteExpansionFirstCorrector
import RadialForcedLinearBounds
import RadialVolterraFarField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

theorem firstCorrector_log_growth {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (kappa : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 0,
      |(firstCorrector sol hs kappa).X r|+|(firstCorrector sol hs kappa).Y r|≤C*radialLogWeight r :=
  (firstCorrector sol hs kappa).log_growth hs (correctorForcingX_continuous sol)
    (correctorForcingY_continuous sol kappa) (sol.corrector_forcing_integrable hs kappa).1
    (sol.corrector_forcing_integrable hs kappa).2

theorem firstCorrector_source_moments {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (kappa : ℝ) :
    let L := firstCorrector sol hs kappa
    IntegrableOn (fun r => radialSourceWeight r*|Real.exp (sol.v r)*(L.Y r-sol.v r^2/2)|) (Ioi 0) ∧
    IntegrableOn (fun r => radialSourceWeight r*|Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*kappa))|) (Ioi 0) := by
  let L := firstCorrector sol hs kappa
  have hh := L.source_moments hs (correctorForcingX_continuous sol)
    (correctorForcingY_continuous sol kappa) (sol.corrector_forcing_integrable hs kappa).1
    (sol.corrector_forcing_integrable hs kappa).2
  constructor
  · apply hh.1.congr_fun _ measurableSet_Ioi
    intro r _
    dsimp only [correctorForcingX]
    have he : Real.exp (sol.v r)*sol.v r^2/2-Real.exp (sol.v r)*L.Y r=
      -(Real.exp (sol.v r)*(L.Y r-sol.v r^2/2)) := by ring
    rw [he,abs_neg]
  · apply hh.2.congr_fun _ measurableSet_Ioi
    intro r _
    dsimp only [correctorForcingY]
    have he : Real.exp (sol.u r)*sol.u r^2/(2*kappa)-Real.exp (sol.u r)*L.X r=
      -(Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*kappa))) := by ring
    rw [he,abs_neg]

theorem firstCorrector_mass_integrable {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (kappa : ℝ) :
    let L := firstCorrector sol hs kappa
    IntegrableOn (fun r => r*(Real.exp (sol.v r)*(L.Y r-sol.v r^2/2))) (Ioi 0) ∧
    IntegrableOn (fun r => (r*Real.log r)*(Real.exp (sol.v r)*(L.Y r-sol.v r^2/2))) (Ioi 0) ∧
    IntegrableOn (fun r => r*(Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*kappa)))) (Ioi 0) ∧
    IntegrableOn (fun r => (r*Real.log r)*(Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*kappa)))) (Ioi 0) := by
  let L := firstCorrector sol hs kappa
  have hcX : ContinuousOn (fun r => Real.exp (sol.v r)*(L.Y r-sol.v r^2/2)) (Ioi 0) :=
    ((Real.continuous_exp.comp_continuousOn sol.equation_v.continuous).mul
      (L.equation_Y.continuous.sub ((sol.equation_v.continuous.pow 2).div_const 2))).mono Ioi_subset_Ici_self
  have hcY : ContinuousOn (fun r => Real.exp (sol.u r)*(L.X r-sol.u r^2/(2*kappa))) (Ioi 0) :=
    ((Real.continuous_exp.comp_continuousOn sol.equation_u.continuous).mul
      (L.equation_X.continuous.sub ((sol.equation_u.continuous.pow 2).div_const (2*kappa)))).mono Ioi_subset_Ici_self
  have hI := firstCorrector_source_moments sol hs kappa
  have hX := radial_source_moments_integrable (hcX.aestronglyMeasurable measurableSet_Ioi)
    (by simpa only [Real.norm_eq_abs] using hI.1)
  have hY := radial_source_moments_integrable (hcY.aestronglyMeasurable measurableSet_Ioi)
    (by simpa only [Real.norm_eq_abs] using hI.2)
  simpa only [smul_eq_mul] using And.intro hX.1 (And.intro hX.2 hY)

theorem firstCorrector_full_log_norm_bound {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (kappa : ℝ) :
    ∃ C : ℝ, 0 < C ∧ radialLogNorm (firstCorrector sol hs kappa).X+
      radialLogNorm (firstCorrector sol hs kappa).Y≤C := by
  let L := firstCorrector sol hs kappa
  obtain ⟨A,hA,hb⟩ := firstCorrector_log_growth sol hs kappa
  have hi := L.source_moments hs (correctorForcingX_continuous sol)
    (correctorForcingY_continuous sol kappa) (sol.corrector_forcing_integrable hs kappa).1
    (sol.corrector_forcing_integrable hs kappa).2
  let IX := ∫ r in Ioi 0,radialSourceWeight r*|correctorForcingX sol r-Real.exp (sol.v r)*L.Y r|
  let IY := ∫ r in Ioi 0,radialSourceWeight r*|correctorForcingY sol kappa r-Real.exp (sol.u r)*L.X r|
  have hIX : 0 ≤ IX := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _))
  have hIY : 0 ≤ IY := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (radialSourceWeight_nonneg hr.le) (abs_nonneg _))
  have hu := L.equation_X.log_norm_of_growth hi.1 (fun r hr =>
    (le_add_of_nonneg_right (abs_nonneg (L.Y r))).trans (hb r hr))
  have hv := L.equation_Y.log_norm_of_growth hi.2 (fun r hr =>
    (le_add_of_nonneg_left (abs_nonneg (L.X r))).trans (hb r hr))
  refine ⟨2*A+IX+IY,by positivity,?_⟩
  change radialLogNorm L.X+radialLogNorm L.Y≤2*A+IX+IY
  change radialLogNorm L.X≤A+IX at hu
  change radialLogNorm L.Y≤A+IY at hv
  linarith

end RadialShooting

#print axioms RadialShooting.firstCorrector_source_moments
#print axioms RadialShooting.firstCorrector_mass_integrable
#print axioms RadialShooting.firstCorrector_full_log_norm_bound
