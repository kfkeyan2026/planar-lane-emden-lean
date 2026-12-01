import NormalizedBoundaryReflectionTargets
import NormalizedBoundaryInvertedDomain
import NormalizedBoundaryUniformComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ENNReal
namespace PlanarPDE.NormalizedBoundary

/-- The target neighborhood is chosen before every member of the family. -/
theorem reflection_cone_family_target_ball
    {ι : Type*} (u v : ι → Plane → ℝ)
    {A E : Set Plane} (hA : IsOpen A) (hE : IsOpen E)
    {e x₀ : Plane} {s₀ a b : ℝ}
    (he : ‖e‖ = 1) (heE : e ∈ E) (hx₀ : ⟪e,x₀⟫_ℝ < s₀)
    (hs₀ : s₀ ∈ Ioo a b) (hy₀ : planeReflection e s₀ x₀ ∈ A)
    (hcompare : ∀ t : ι, ∀ d ∈ E, ‖d‖ = 1 → ∀ s ∈ Icc a b,
      ∀ x ∈ reflectionCap A d s, u t x ≤ u t (planeReflection d s x) ∧
        v t x ≤ v t (planeReflection d s x)) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ Metric.ball (planeReflection e s₀ x₀) η ⊆ A ∧
      ∀ t : ι, ∀ x ∈ A ∩ Metric.ball x₀ r,
        ∀ y ∈ Metric.ball (planeReflection e s₀ x₀) η, u t x ≤ u t y ∧ v t x ≤ v t y := by
  obtain ⟨r,hr,hparams⟩ := reflection_pair_parameters_near he hx₀ hs₀ hE heE
  obtain ⟨t,ht,hsub⟩ := Metric.isOpen_iff.mp hA _ hy₀
  refine ⟨r,min r t,hr,lt_min hr ht,(Metric.ball_subset_ball (min_le_right _ _)).trans hsub,?_⟩
  intro i x hx y hy
  have hp := hparams x hx.2 y (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hc := hcompare i (pairReflectionDirection x y) hp.2.1 (pairReflectionDirection_norm hp.1)
    (pairReflectionLevel x y) ⟨hp.2.2.1.le,hp.2.2.2.le⟩ x ⟨hx.1,pairReflectionLevel_lt hp.1⟩
  simpa only [planeReflection_pair_parameters hp.1] using hc

/-- Pull a fixed open comparison ball back to physical coordinates. The
physical comparison set is itself a ball, so its positive area does not rely
on an unproved Jacobian estimate. -/
theorem kelvin_comparison_ball_transfer
    {ι : Type*} (u v : ι → Plane → ℝ)
    (c : Plane) {R : ℝ} (hR : R ≠ 0) {Ω A : Set Plane}
    (hmap : MapsTo (centeredKelvinBackward c R) A Ω)
    (hback : MapsTo (centeredKelvinForward c R) Ω A)
    {x₀ y₀ : Plane} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (hball : ball y₀ η ⊆ A)
    (hcompare : ∀ t : ι, ∀ x ∈ A ∩ ball x₀ r, ∀ y ∈ ball y₀ η,
      u t (centeredKelvinBackward c R x) ≤ u t (centeredKelvinBackward c R y) ∧
        v t (centeredKelvinBackward c R x) ≤ v t (centeredKelvinBackward c R y)) :
    ∃ r' η' : ℝ, 0 < r' ∧ 0 < η' ∧ ball (centeredKelvinBackward c R y₀) η' ⊆ Ω ∧
      ∀ t : ι, ∀ x ∈ Ω ∩ ball (centeredKelvinBackward c R x₀) r',
        ∀ y ∈ ball (centeredKelvinBackward c R y₀) η', u t x ≤ u t y ∧ v t x ≤ v t y := by
  have hne (z : Plane) (hz : z ≠ 0) : centeredKelvinBackward c R z ≠ c := by
    intro hh
    have he := congrArg (centeredKelvinForward c R) hh
    rw [centeredKelvin_forward_backward c hR] at he
    exact hz (by simpa [centeredKelvinForward] using he)
  have hxc : Tendsto (centeredKelvinForward c R) (𝓝 (centeredKelvinBackward c R x₀)) (𝓝 x₀) := by
    simpa only [ContinuousAt,centeredKelvin_forward_backward c hR] using
      centeredKelvinForward_continuousAt c R (hne x₀ hx₀)
  have hyc : Tendsto (centeredKelvinForward c R) (𝓝 (centeredKelvinBackward c R y₀)) (𝓝 y₀) := by
    simpa only [ContinuousAt,centeredKelvin_forward_backward c hR] using
      centeredKelvinForward_continuousAt c R (hne y₀ hy₀)
  obtain ⟨r',hr',hxball⟩ := Metric.mem_nhds_iff.mp (hxc (ball_mem_nhds x₀ hr))
  obtain ⟨η',hη',hyball⟩ := Metric.mem_nhds_iff.mp (hyc (ball_mem_nhds y₀ hη))
  have htarget : ball (centeredKelvinBackward c R y₀) η' ⊆ Ω := by
    intro y hy
    have hh := hmap (hball (hyball hy))
    simpa only [centeredKelvin_backward_forward c hR] using hh
  refine ⟨r',η',hr',hη',htarget,?_⟩
  intro t x hx y hy
  have hh := hcompare t (centeredKelvinForward c R x) ⟨hback hx.1,hxball hx.2⟩
    (centeredKelvinForward c R y) (hyball hy)
  simpa only [centeredKelvin_backward_forward c hR] using hh

/-- A fixed cone of geometric reflection travel produces actual physical
local comparison sets, uniformly over every function pair with that travel. -/
theorem kelvin_reflection_family_local_sets
    {ι : Type*} (u v : ι → Plane → ℝ)
    (c : Plane) {R : ℝ} (hR : R ≠ 0) {Ω A E : Set Plane}
    (hA : IsOpen A) (hE : IsOpen E) (hzero : (0 : Plane) ∉ A)
    (hmap : MapsTo (centeredKelvinBackward c R) A Ω)
    (hback : MapsTo (centeredKelvinForward c R) Ω A)
    {e x₀ : Plane} {s₀ a b : ℝ} (hx₀zero : x₀ ≠ 0)
    (he : ‖e‖ = 1) (heE : e ∈ E) (hx₀ : ⟪e,x₀⟫_ℝ < s₀)
    (hs₀ : s₀ ∈ Ioo a b) (hy₀ : planeReflection e s₀ x₀ ∈ A)
    (hcompare : ∀ t : ι, ∀ d ∈ E, ‖d‖ = 1 → ∀ s ∈ Icc a b,
      ∀ x ∈ reflectionCap A d s,
        u t (centeredKelvinBackward c R x) ≤ u t (centeredKelvinBackward c R (planeReflection d s x)) ∧
        v t (centeredKelvinBackward c R x) ≤ v t (centeredKelvinBackward c R (planeReflection d s x))) :
    ∃ U I : Set Plane, IsOpen U ∧ centeredKelvinBackward c R x₀ ∈ U ∧
      MeasurableSet I ∧ I ⊆ Ω ∧ 0 < volume.real I ∧
      ∀ t : ι, ∀ z ∈ Ω ∩ U, ∀ y ∈ I, u t z ≤ u t y ∧ v t z ≤ v t y := by
  obtain ⟨r,η,hr,hη,hball,hcmp⟩ := reflection_cone_family_target_ball
    (fun t x => u t (centeredKelvinBackward c R x))
    (fun t x => v t (centeredKelvinBackward c R x))
    hA hE he heE hx₀ hs₀ hy₀ hcompare
  have hyne : planeReflection e s₀ x₀ ≠ 0 := fun hh => hzero (hh ▸ hy₀)
  obtain ⟨r',η',hr',hη',hsub,hphysical⟩ := kelvin_comparison_ball_transfer u v c hR
    hmap hback hx₀zero hyne hr hη hball hcmp
  refine ⟨ball (centeredKelvinBackward c R x₀) r',
    ball (centeredKelvinBackward c R (planeReflection e s₀ x₀)) η',
    isOpen_ball,mem_ball_self hr',isOpen_ball.measurableSet,hsub,?_,hphysical⟩
  exact ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume (nonempty_ball.mpr hη')).ne')
    isBounded_ball.measure_lt_top.ne

end PlanarPDE.NormalizedBoundary

