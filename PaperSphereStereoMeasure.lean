import PaperSphereStereoInvariance
import PaperSphereInvariantMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open OAI.CKSSphericalHarmonics
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem stereoSphere_continuous : Continuous stereoSphere := by
  apply Continuous.subtype_mk
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>(stereoCoordinate_smooth i).continuous)

def stereoPlaneMeasure : Measure E := volume.withDensity (fun x=>ENNReal.ofReal (stereoDensity x))
def stereoSurfaceMeasure : Measure Sphere := Measure.map stereoSphere stereoPlaneMeasure

instance stereoPlaneMeasure_finite : IsFiniteMeasure stereoPlaneMeasure :=
  isFiniteMeasure_withDensity_ofReal stereoDensity_integrable.hasFiniteIntegral

instance stereoSurfaceMeasure_finite : IsFiniteMeasure stereoSurfaceMeasure := by
  unfold stereoSurfaceMeasure
  infer_instance

theorem stereoSurfaceMeasure_integral {g:Sphere→ℝ}
    (hg:AEStronglyMeasurable g stereoSurfaceMeasure) :
    (∫s,g s ∂stereoSurfaceMeasure)=∫x:E,stereoDensity x*g (stereoSphere x) := by
  rw [stereoSurfaceMeasure,integral_map stereoSphere_continuous.measurable.aemeasurable hg]
  rw [stereoPlaneMeasure,integral_withDensity_eq_integral_toReal_smul
    (f:=fun x:E=>ENNReal.ofReal (stereoDensity x))
    (ENNReal.measurable_ofReal.comp stereoDensity_continuous.measurable)
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (stereoDensity_pos _).le,smul_eq_mul]

theorem stereoSurfaceMeasure_mass :
    stereoSurfaceMeasure.real univ=∫x:E,stereoDensity x := by
  have hh:=stereoSurfaceMeasure_integral (g:=fun _=>1) aestronglyMeasurable_const
  simpa only [integral_const,smul_eq_mul,mul_one] using hh

theorem stereoSurfaceMeasure_mass_pos : 0<stereoSurfaceMeasure.real univ := by
  rw [stereoSurfaceMeasure_mass]
  apply (integral_pos_iff_support_of_nonneg (fun x=>(stereoDensity_pos x).le)
    stereoDensity_integrable).mpr
  have he:Function.support stereoDensity=univ:=by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (stereoDensity_pos x).ne'
  rw [he]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

theorem sphereSurface_mass_pos : 0<surfaceMeasure.real univ := by
  have hne:toL2 (1:C(Sphere,ℝ))≠0:=by
    intro hh
    exact sphere_constant_nonzero (toL2_injective (by simpa only [map_zero] using hh))
  have he:‖toL2 (1:C(Sphere,ℝ))‖^2=surfaceMeasure.real univ:=by
    rw [←real_inner_self_eq_norm_sq]
    change inner ℝ (ContinuousMap.toLp 2 surfaceMeasure ℝ 1)
      (ContinuousMap.toLp 2 surfaceMeasure ℝ 1)=_
    rw [MeasureTheory.ContinuousMap.inner_toLp]
    simp
  rw [←he]
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- The stereographic pushforward is a positive scalar multiple of the
actual spherical volume. Its invariance and normalization are proved, not
postulated as a change-of-variables assumption. -/
theorem stereoSurfaceMeasure_eq_surface :
    ∃c:ℝ,0<c ∧stereoSurfaceMeasure=ENNReal.ofReal c • surfaceMeasure := by
  let c:ℝ:=stereoSurfaceMeasure.real univ/surfaceMeasure.real univ
  have hc:0<c:=div_pos stereoSurfaceMeasure_mass_pos sphereSurface_mass_pos
  let : IsFiniteMeasure (ENNReal.ofReal c • surfaceMeasure):=
    surfaceMeasure.smul_finite ENNReal.ofReal_ne_top
  refine ⟨c,hc,?_⟩
  apply sphere_measure_eq_of_angular_invariant
  · intro p
    rw [stereoSurfaceMeasure_integral (sphereEval (angularLaplacian p)).continuous.aestronglyMeasurable]
    simpa only [stereoEval_sphere] using stereo_angular_laplacian_integral_zero p
  · intro p
    rw [integral_smul_measure]
    have hh:(∫s,sphereEval (angularLaplacian p) s ∂surfaceMeasure)=0:=by
      simpa only [sphereIntegral_apply] using sphereIntegral_angular_laplacian p
    rw [hh,smul_zero]
  · rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hc.le]
    dsimp only [c]
    exact (div_mul_cancel₀ (stereoSurfaceMeasure.real univ) sphereSurface_mass_pos.ne').symm

end PlanarArxiv.MorseSphere
