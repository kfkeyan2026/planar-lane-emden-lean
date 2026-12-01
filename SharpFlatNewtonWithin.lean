import SharpCompactFlatNewton

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis

theorem complex_upper_uniqueDiff : UniqueDiffOn ℝ {z : ℂ | 0≤z.im} := by
  apply uniqueDiffOn_convex (convex_halfSpace_im_ge 0)
  refine ⟨Complex.I,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
    (by simp : (0:ℝ)<Complex.I.im)) (fun z hz=>(show 0<z.im from hz).le)

private theorem halfDisk_eqOn_eventuallyEqWithin {f g : ℂ → ℝ} {R : ℝ}
    (he : EqOn f g {z : ℂ | ‖z‖≤R ∧ 0≤z.im}) {x : ℂ} (hx : ‖x‖<R) :
    f =ᶠ[𝓝[{z : ℂ | 0≤z.im}] x] g := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_norm continuous_const).mem_nhds hx),self_mem_nhdsWithin] with z hz hi
  exact he ⟨hz.le,hi⟩

/-- Canonical flat inverse: the literal integral itself, not only a selected
extension, is C2 within the closed half-plane. -/
theorem compact_holder_oddNewton_contDiffOn {f : ℂ → ℝ} (hc : HasCompactSupport f)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderWith K α f) :
    ContDiffOn ℝ 2 (logarithmicPotential (oddReflection f)) {z : ℂ | 0≤z.im} := by
  intro x hx
  obtain ⟨u,_,hu,_,he,_,_⟩ := compact_holder_flat_newton_solution hc hα hα1 hf
    (show (0:ℝ)<‖x‖+1 by positivity)
  have heq := halfDisk_eqOn_eventuallyEqWithin he (show ‖x‖<‖x‖+1 by linarith)
  exact hu.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq heq.symm
    (he ⟨by linarith,hx⟩).symm

/-- True iterated derivatives within the closed half-plane retain the same
Holder modulus up to its boundary on any bounded half-disk. -/
theorem compact_holder_oddNewton_within_hessian {f : ℂ → ℝ} (hc : HasCompactSupport f)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderWith K α f)
    {R : ℝ} (hR : 0<R) :
    ∃ C : ℝ≥0,HolderOnWith C α
      (iteratedFDerivWithin ℝ 2 (logarithmicPotential (oddReflection f)) {z : ℂ | 0≤z.im})
      {z : ℂ | ‖z‖≤R ∧ 0≤z.im} := by
  obtain ⟨u,_,hu,⟨C,hC⟩,he,_,_⟩ := compact_holder_flat_newton_solution hc hα hα1 hf
    (show (0:ℝ)<R+1 by linarith)
  have hid (x : ℂ) (hx : ‖x‖≤R ∧ 0≤x.im) :
      iteratedFDerivWithin ℝ 2 (logarithmicPotential (oddReflection f)) {z : ℂ | 0≤z.im} x=
        iteratedFDeriv ℝ 2 u x := by
    have heq := halfDisk_eqOn_eventuallyEqWithin he (show ‖x‖<R+1 by linarith [hx.1])
    rw [heq.symm.iteratedFDerivWithin_eq (he ⟨by linarith [hx.1],hx.2⟩).symm 2]
    exact iteratedFDerivWithin_eq_iteratedFDeriv complex_upper_uniqueDiff hu.contDiffAt hx.2
  refine ⟨C,?_⟩
  intro x hx y hy
  rw [hid x hx,hid y hy]
  exact hC x y

theorem compact_holder_oddNewton_poisson {f : ℂ → ℝ} (hc : HasCompactSupport f)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderWith K α f)
    (z : ℂ) (hz : 0<z.im) :
    -Laplacian.laplacian (logarithmicPotential (oddReflection f)) z=f z := by
  obtain ⟨u,_,_,_,he,_,hp⟩ := compact_holder_flat_newton_solution hc hα hα1 hf
    (show (0:ℝ)<‖z‖+1 by positivity)
  have heq : u =ᶠ[𝓝 z] logarithmicPotential (oddReflection f) := by
    have ho : IsOpen {w : ℂ | ‖w‖<‖z‖+1 ∧ 0<w.im} :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    filter_upwards [ho.mem_nhds (show ‖z‖<‖z‖+1 ∧ 0<z.im from ⟨by linarith,hz⟩)] with w hw
    exact he ⟨hw.1.le,hw.2.le⟩
  rw [← (laplacian_congr_nhds heq).eq_of_nhds]
  exact hp z (by linarith) hz

end RadialPower.SharpSchauder
